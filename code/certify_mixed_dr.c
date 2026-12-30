/*
 * Zero-libm pure ISO C99 exact checked rational interval certifier
 * for the mixed Dirichlet-Robin conditional ratio envelope witness:
 *   k = pi / 2, b = pi / (2 * sqrt(3)) < 1, j = 2,
 *   r * (pi / 3) - pi - atan(r * sqrt(3)) = 0
 * rewritten via atan(r * sqrt(3)) = pi / 2 - atan(1 / (r * sqrt(3))) as:
 *   G(r) = (r / 3 - 3 / 2) * pi + atan(1 / (r * sqrt(3))).
 *
 * Uses 1024-bit (32 x 32-bit limbs) checked integer and reduced rational arithmetic
 * with zero floating-point operations and zero libm calls.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NLIMBS 32

typedef struct {
    uint32_t w[NLIMBS];
} BigU;

typedef struct {
    int sign; /* -1, 0, +1 */
    BigU num;
    BigU den; /* always > 0 */
} Rat;

static void die_msg(const char *msg) {
    fprintf(stderr, "CERTIFIER ERROR: %s\n", msg);
    exit(2);
}

static BigU big_zero(void) {
    BigU r;
    memset(&r, 0, sizeof(r));
    return r;
}

static BigU big_u64(uint64_t v) {
    BigU r = big_zero();
    r.w[0] = (uint32_t)(v & 0xFFFFFFFFu);
    r.w[1] = (uint32_t)(v >> 32);
    return r;
}

static int big_is_zero(const BigU *a) {
    int i;
    for (i = 0; i < NLIMBS; ++i) {
        if (a->w[i] != 0) return 0;
    }
    return 1;
}

static int big_cmp(const BigU *a, const BigU *b) {
    int i;
    for (i = NLIMBS - 1; i >= 0; --i) {
        if (a->w[i] > b->w[i]) return 1;
        if (a->w[i] < b->w[i]) return -1;
    }
    return 0;
}

static BigU big_add(const BigU *a, const BigU *b) {
    BigU r = big_zero();
    uint64_t carry = 0;
    int i;
    for (i = 0; i < NLIMBS; ++i) {
        uint64_t s = (uint64_t)a->w[i] + (uint64_t)b->w[i] + carry;
        r.w[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    if (carry != 0) die_msg("BigU addition overflow");
    return r;
}

static BigU big_sub(const BigU *a, const BigU *b) {
    BigU r = big_zero();
    uint64_t borrow = 0;
    int i;
    if (big_cmp(a, b) < 0) die_msg("BigU subtraction underflow");
    for (i = 0; i < NLIMBS; ++i) {
        uint64_t av = a->w[i];
        uint64_t bv = (uint64_t)b->w[i] + borrow;
        if (av >= bv) {
            r.w[i] = (uint32_t)(av - bv);
            borrow = 0;
        } else {
            r.w[i] = (uint32_t)(((uint64_t)1 << 32) + av - bv);
            borrow = 1;
        }
    }
    return r;
}

static BigU big_mul(const BigU *a, const BigU *b) {
    uint64_t prod[2 * NLIMBS];
    BigU r = big_zero();
    int i, j;
    memset(prod, 0, sizeof(prod));
    for (i = 0; i < NLIMBS; ++i) {
        uint64_t carry = 0;
        if (a->w[i] == 0) continue;
        for (j = 0; j < NLIMBS; ++j) {
            uint64_t cur = prod[i + j] + (uint64_t)a->w[i] * (uint64_t)b->w[j] + carry;
            prod[i + j] = cur & 0xFFFFFFFFu;
            carry = cur >> 32;
        }
        if (i + NLIMBS < 2 * NLIMBS) {
            prod[i + NLIMBS] += carry;
        } else if (carry != 0) {
            die_msg("BigU multiplication overflow");
        }
    }
    for (i = NLIMBS; i < 2 * NLIMBS; ++i) {
        if (prod[i] != 0) die_msg("BigU multiplication overflow (>1024 bits)");
    }
    for (i = 0; i < NLIMBS; ++i) r.w[i] = (uint32_t)prod[i];
    return r;
}

static void big_lshift1_inplace(BigU *a) {
    uint32_t carry = 0;
    int i;
    for (i = 0; i < NLIMBS; ++i) {
        uint32_t nxt = a->w[i] >> 31;
        a->w[i] = (a->w[i] << 1) | carry;
        carry = nxt;
    }
    if (carry != 0) die_msg("BigU left shift overflow");
}

static void big_rshift1_inplace(BigU *a) {
    uint32_t carry = 0;
    int i;
    for (i = NLIMBS - 1; i >= 0; --i) {
        uint32_t nxt = a->w[i] & 1u;
        a->w[i] = (a->w[i] >> 1) | (carry << 31);
        carry = nxt;
    }
}

static int big_top_bit(const BigU *a) {
    int i, b;
    for (i = NLIMBS - 1; i >= 0; --i) {
        if (a->w[i] != 0) {
            for (b = 31; b >= 0; --b) {
                if ((a->w[i] >> b) & 1u) return i * 32 + b;
            }
        }
    }
    return -1;
}

static BigU big_div_exact(const BigU *a, const BigU *b) {
    BigU q = big_zero();
    BigU rem = big_zero();
    int bit, top;
    if (big_is_zero(b)) die_msg("BigU division by zero");
    top = big_top_bit(a);
    for (bit = top; bit >= 0; --bit) {
        big_lshift1_inplace(&rem);
        if ((a->w[bit / 32] >> (bit % 32)) & 1u) rem.w[0] |= 1u;
        if (big_cmp(&rem, b) >= 0) {
            rem = big_sub(&rem, b);
            q.w[bit / 32] |= (uint32_t)1u << (bit % 32);
        }
    }
    if (!big_is_zero(&rem)) die_msg("Non-exact GCD division");
    return q;
}

static BigU big_gcd(BigU u, BigU v) {
    int shift = 0;
    if (big_is_zero(&u)) return v;
    if (big_is_zero(&v)) return u;
    while (((u.w[0] | v.w[0]) & 1u) == 0u) {
        big_rshift1_inplace(&u);
        big_rshift1_inplace(&v);
        shift++;
    }
    while ((u.w[0] & 1u) == 0u) big_rshift1_inplace(&u);
    do {
        while ((v.w[0] & 1u) == 0u) big_rshift1_inplace(&v);
        if (big_cmp(&u, &v) > 0) {
            BigU tmp = u;
            u = v;
            v = tmp;
        }
        v = big_sub(&v, &u);
    } while (!big_is_zero(&v));
    while (shift > 0) {
        big_lshift1_inplace(&u);
        shift--;
    }
    return u;
}

static Rat rat_make(int sign, BigU num, BigU den) {
    Rat r;
    BigU g;
    if (big_is_zero(&den)) die_msg("Rational zero denominator");
    if (big_is_zero(&num) || sign == 0) {
        r.sign = 0;
        r.num = big_zero();
        r.den = big_u64(1);
        return r;
    }
    g = big_gcd(num, den);
    r.sign = (sign > 0) ? 1 : -1;
    r.num = big_div_exact(&num, &g);
    r.den = big_div_exact(&den, &g);
    return r;
}

static Rat rat_i64(int64_t n, uint64_t d) {
    int s = (n < 0) ? -1 : (n > 0 ? 1 : 0);
    uint64_t an = (n < 0) ? (uint64_t)(-(n + 1)) + 1u : (uint64_t)n;
    return rat_make(s, big_u64(an), big_u64(d));
}

static Rat rat_neg(Rat a) {
    a.sign = -a.sign;
    return a;
}

static Rat rat_add(Rat a, Rat b) {
    BigU ad, bc, den;
    if (a.sign == 0) return b;
    if (b.sign == 0) return a;
    ad = big_mul(&a.num, &b.den);
    bc = big_mul(&b.num, &a.den);
    den = big_mul(&a.den, &b.den);
    if (a.sign == b.sign) {
        return rat_make(a.sign, big_add(&ad, &bc), den);
    } else {
        int c = big_cmp(&ad, &bc);
        if (c == 0) return rat_i64(0, 1);
        if (c > 0) return rat_make(a.sign, big_sub(&ad, &bc), den);
        return rat_make(b.sign, big_sub(&bc, &ad), den);
    }
}

static Rat rat_sub(Rat a, Rat b) {
    return rat_add(a, rat_neg(b));
}

static Rat rat_mul(Rat a, Rat b) {
    if (a.sign == 0 || b.sign == 0) return rat_i64(0, 1);
    return rat_make(a.sign * b.sign, big_mul(&a.num, &b.num), big_mul(&a.den, &b.den));
}

static Rat rat_div(Rat a, Rat b) {
    if (b.sign == 0) die_msg("Rational division by zero");
    if (a.sign == 0) return rat_i64(0, 1);
    return rat_make(a.sign * b.sign, big_mul(&a.num, &b.den), big_mul(&a.den, &b.num));
}

static int rat_cmp(Rat a, Rat b) {
    Rat d = rat_sub(a, b);
    return d.sign;
}

/* Alternating Taylor partial sum for atan(x), x in (0, 1]:
 * n_terms = 2*m   => lower bound (even truncation)
 * n_terms = 2*m+1 => upper bound (odd truncation)
 */
static Rat atan_taylor(Rat x, int n_terms, int sign_flip_bug) {
    Rat s = rat_i64(0, 1);
    Rat xp = x;
    Rat x2 = rat_mul(x, x);
    int k;
    for (k = 0; k < n_terms; ++k) {
        Rat term = rat_div(xp, rat_i64((int64_t)(2 * k + 1), 1));
        int sgn = ((k % 2) == 0) ? 1 : -1;
        if (sign_flip_bug && k == 1) sgn = 1; /* injected sabotage */
        if (sgn > 0) s = rat_add(s, term);
        else s = rat_sub(s, term);
        xp = rat_mul(xp, x2);
    }
    return s;
}

typedef struct {
    int flip_machin_sign;
    int flip_taylor_sign;
    int swap_sqrt3_bounds;
    int force_wrong_r3;
} MutConfig;

static int run_certificate(const MutConfig *mut, int verbose) {
    Rat pi_lo, pi_hi, s_lo, s_hi;
    Rat rL, rR, r3, third, three_halves, one;
    Rat uL_hi, uR_lo, u3_hi, G_L_hi, G_R_lo, G_3_hi;
    Rat width, max_width;
    Rat pi_22_7, b_sq_num;

    /* 1. Certify pi < 22/7 and 22^2 < 12 * 7^2 => b = pi/(2*sqrt(3)) < 1 */
    /* Machin: pi/4 = 4*atan(1/5) - atan(1/239) */
    {
        Rat t1_lo = atan_taylor(rat_i64(1, 5), 6, mut->flip_taylor_sign);
        Rat t1_hi = atan_taylor(rat_i64(1, 5), 7, mut->flip_taylor_sign);
        Rat t2_lo = atan_taylor(rat_i64(1, 239), 2, 0);
        Rat t2_hi = atan_taylor(rat_i64(1, 239), 3, 0);
        Rat four = rat_i64(4, 1);
        if (mut->flip_machin_sign) {
            pi_lo = rat_mul(four, rat_add(rat_mul(four, t1_lo), t2_lo));
            pi_hi = rat_mul(four, rat_add(rat_mul(four, t1_hi), t2_hi));
        } else {
            pi_lo = rat_mul(four, rat_sub(rat_mul(four, t1_lo), t2_hi));
            pi_hi = rat_mul(four, rat_sub(rat_mul(four, t1_hi), t2_lo));
        }
    }

    pi_22_7 = rat_i64(22, 7);
    if (rat_cmp(pi_lo, rat_i64(314159265, 100000000)) <= 0) {
        if (verbose) fprintf(stderr, "FAIL: pi_lo <= 3.14159265\n");
        return 1;
    }
    if (rat_cmp(pi_hi, pi_22_7) >= 0) {
        if (verbose) fprintf(stderr, "FAIL: pi_hi >= 22/7\n");
        return 1;
    }
    /* Exact integer check: 22^2 < 12 * 7^2 (484 < 588) */
    b_sq_num = rat_sub(rat_i64(12 * 7 * 7, 1), rat_i64(22 * 22, 1));
    if (b_sq_num.sign <= 0) {
        if (verbose) fprintf(stderr, "FAIL: 22^2 < 12*7^2 failed\n");
        return 1;
    }

    /* 2. Certify Pell bounds for sqrt(3): 18817^2 - 3*10864^2 = 1 */
    if (mut->swap_sqrt3_bounds) {
        s_lo = rat_i64(18817, 10864);
        s_hi = rat_i64(3 * 10864, 18817);
    } else {
        s_lo = rat_i64(3 * 10864, 18817);
        s_hi = rat_i64(18817, 10864);
    }
    if (rat_cmp(rat_mul(s_lo, s_lo), rat_i64(3, 1)) >= 0) {
        if (verbose) fprintf(stderr, "FAIL: s_lo^2 >= 3\n");
        return 1;
    }
    if (rat_cmp(rat_mul(s_hi, s_hi), rat_i64(3, 1)) <= 0) {
        if (verbose) fprintf(stderr, "FAIL: s_hi^2 <= 3\n");
        return 1;
    }

    /* 3. Bracket j = 2 root r in (4.37469, 4.37470) and reject r = 3 */
    rL = mut->force_wrong_r3 ? rat_i64(3, 1) : rat_i64(437469, 100000);
    rR = rat_i64(437470, 100000);
    r3 = rat_i64(3, 1);
    third = rat_i64(1, 3);
    three_halves = rat_i64(3, 2);
    one = rat_i64(1, 1);

    /* G(r) = (r/3 - 3/2)*pi + atan(1/(r*sqrt(3))) */
    /* For r < 4.5, (r/3 - 3/2) < 0:
     * upper bound uses pi_lo and atan_hi(1/(r * s_lo))
     * lower bound uses pi_hi and atan_lo(1/(r * s_hi))
     */
    uL_hi = rat_div(one, rat_mul(rL, s_lo));
    G_L_hi = rat_add(rat_mul(rat_sub(rat_mul(rL, third), three_halves), pi_lo),
                     atan_taylor(uL_hi, 5, mut->flip_taylor_sign));

    uR_lo = rat_div(one, rat_mul(rR, s_hi));
    G_R_lo = rat_add(rat_mul(rat_sub(rat_mul(rR, third), three_halves), pi_hi),
                     atan_taylor(uR_lo, 4, mut->flip_taylor_sign));

    u3_hi = rat_div(one, rat_mul(r3, s_lo));
    G_3_hi = rat_add(rat_mul(rat_sub(rat_mul(r3, third), three_halves), pi_lo),
                     atan_taylor(u3_hi, 5, mut->flip_taylor_sign));

    /* Check r = 3 is strictly rejected (G(3) <= G_3_hi < 0) */
    if (G_3_hi.sign >= 0) {
        if (verbose) fprintf(stderr, "FAIL: r=3 not rejected (G_3_hi >= 0)\n");
        return 1;
    }
    /* Every valid root bracket must satisfy rL > 2j - 1 = 3 unconditionally */
    if (rat_cmp(rL, r3) <= 0) {
        if (verbose) fprintf(stderr, "FAIL: bracket left endpoint rL <= 3 rejected\n");
        return 1;
    }

    if (G_L_hi.sign >= 0) {
        if (verbose) fprintf(stderr, "FAIL: G_L_hi >= 0 (opposite sign failed)\n");
        return 1;
    }
    if (G_R_lo.sign <= 0) {
        if (verbose) fprintf(stderr, "FAIL: G_R_lo <= 0 (opposite sign failed)\n");
        return 1;
    }

    width = rat_sub(rR, rL);
    max_width = rat_i64(1, 10000);
    if (rat_cmp(width, max_width) >= 0) {
        if (verbose) fprintf(stderr, "FAIL: bracket width >= 1e-4\n");
        return 1;
    }

    if (verbose) {
        printf("C99 zero-libm exact rational certificate:\n");
        printf("  pi enclosure in (3.14159265, 22/7): PASS (Machin 6/7-term)\n");
        printf("  b = pi/(2*sqrt(3)) < 1 via 22^2=484 < 12*7^2=588: PASS\n");
        printf("  sqrt(3) Pell bracket [32592/18817, 18817/10864]: PASS\n");
        printf("  r = 3 strictly rejected (G_3_hi < 0): PASS\n");
        printf("  r_L = %lu/%lu => G_L_hi < 0: PASS\n", (unsigned long)rL.num.w[0], (unsigned long)rL.den.w[0]);
        printf("  r_R = %lu/%lu => G_R_lo > 0: PASS\n", (unsigned long)rR.num.w[0], (unsigned long)rR.den.w[0]);
        printf("  bracket width = %lu/%lu < 1/10000: PASS\n", (unsigned long)width.num.w[0], (unsigned long)width.den.w[0]);
        printf("CERTIFIED PASS\n");
    }
    return 0;
}

static int run_selftest(void) {
    MutConfig clean_control = {0, 0, 0, 0};
    MutConfig mutant_machin = {1, 0, 0, 0};
    MutConfig mutant_taylor = {0, 1, 0, 0};
    MutConfig mutant_sqrt3 = {0, 0, 1, 0};
    MutConfig mutant_wrong_r3 = {0, 0, 0, 1};

    if (run_certificate(&clean_control, 0) != 0) return 1;
    if (run_certificate(&mutant_machin, 0) == 0) return 1;
    if (run_certificate(&mutant_taylor, 0) == 0) return 1;
    if (run_certificate(&mutant_sqrt3, 0) == 0) return 1;
    if (run_certificate(&mutant_wrong_r3, 0) == 0) return 1;
    printf("SELFTEST PASS: 1 clean control passed; 4/4 sabotaged mutants rejected.\n");
    return 0;
}

int main(int argc, char **argv) {
    MutConfig clean = {0, 0, 0, 0};
    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    return run_certificate(&clean, 1);
}
