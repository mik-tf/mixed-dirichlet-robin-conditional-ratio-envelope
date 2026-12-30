import Mathlib

namespace MixedDR

noncomputable def envelopeF (b k : ℝ) : ℝ :=
  Real.arctan (k / b)

noncomputable def envelopeG (j : ℕ) (b k r : ℝ) : ℝ :=
  r * envelopeF b k - ((j : ℝ) - 1) * Real.pi - envelopeF b (r * k)

private lemma sin_gt_jordan_strict {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    (2 / Real.pi) * x < Real.sin x := by
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 Real.pi) Real.sin := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 Real.pi) Real.continuous_sin.continuousOn
    intro y hy
    have hy' : y ∈ Set.Ioo 0 Real.pi := by simpa [interior_Icc] using hy
    have hd2 : HasDerivAt (deriv Real.sin) (-Real.sin y) y := by
      rw [Real.deriv_sin]
      exact Real.hasDerivAt_cos y
    simpa [hd2.deriv] using Real.sin_pos_of_pos_of_lt_pi hy'.1 hy'.2
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpmem : (Real.pi / 2 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  let t : ℝ := x / (Real.pi / 2)
  have ht0 : 0 < t := div_pos hx0 (by positivity)
  have ht1 : 0 < 1 - t := sub_pos.mpr ((div_lt_one (by positivity)).mpr hx1)
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb := hconc.2 h0mem hpmem (by linarith [Real.pi_pos]) ht1 ht0 hsum
  have hx_eq : (1 - t) • (0 : ℝ) + t • (Real.pi / 2) = x := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    field_simp [Real.pi_ne_zero]
  rw [hx_eq, Real.sin_zero, Real.sin_pi_div_two] at hcomb
  have hrhs : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = (2 / Real.pi) * x := by
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, t]
    field_simp [Real.pi_ne_zero]
  linarith

theorem stopped_sine_domination_strict
    {j : ℕ} (hj : 2 ≤ j) {r θ : ℝ}
    (hr : 2 * (j : ℝ) - 1 ≤ r)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ (j : ℝ) * Real.pi / r) :
    |Real.sin (r * θ)| < r * Real.sin θ := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hr3 : (3 : ℝ) ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  by_cases hcase : θ ≤ Real.pi / r
  · have hrθ_pos : 0 < r * θ := mul_pos hr_pos hθ0
    have hrθ_le : r * θ ≤ Real.pi := by
      have := mul_le_mul_of_nonneg_left hcase hr_pos.le
      rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
    have hsin_nonneg : 0 ≤ Real.sin (r * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hrθ_pos.le hrθ_le
    rw [abs_of_nonneg hsin_nonneg]
    let g : ℝ → ℝ := fun t => r * Real.sin t - Real.sin (r * t)
    have hderiv : ∀ t : ℝ, HasDerivAt g (r * Real.cos t - r * Real.cos (r * t)) t := by
      intro t
      have h1 : HasDerivAt (fun y => r * Real.sin y) (r * Real.cos t) t :=
        (Real.hasDerivAt_sin t).const_mul r
      have h2 : HasDerivAt (fun y => Real.sin (r * y)) (Real.cos (r * t) * (r * 1)) t :=
        (Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)
      have hsub := h1.sub h2
      have heq : r * Real.cos t - r * Real.cos (r * t) = r * Real.cos t - Real.cos (r * t) * (r * 1) := by ring
      rw [heq]
      exact hsub
    have hmono : StrictMonoOn g (Set.Icc 0 (Real.pi / r)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / r))
      · exact ((continuous_const.mul Real.continuous_sin).sub
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
      · intro t ht
        have ht' : t ∈ Set.Ioo 0 (Real.pi / r) := by simpa [interior_Icc] using ht
        rw [(hderiv t).deriv]
        have ht_le_pi : r * t < Real.pi := by
          have := mul_lt_mul_of_pos_left ht'.2 hr_pos
          rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
        have ht_lt_rt : t < r * t := lt_mul_of_one_lt_left ht'.1 (by linarith)
        have hcos := Real.strictAntiOn_cos ⟨ht'.1.le, by linarith [ht_lt_rt, ht_le_pi]⟩
          ⟨by linarith [ht'.1, ht_lt_rt], ht_le_pi.le⟩ ht_lt_rt
        nlinarith
    have hg0 : g 0 = 0 := by simp [g]
    have hgt := hmono ⟨le_rfl, by positivity⟩ ⟨hθ0.le, hcase⟩ hθ0
    dsimp [g] at hgt
    linarith
  · push Not at hcase
    have hr_ge_jp1 : (j : ℝ) + 1 ≤ r := by linarith
    have hθ_ub : θ ≤ Real.pi - Real.pi / r := by
      have h1 : (j : ℝ) * Real.pi / r ≤ (r - 1) * Real.pi / r := by
        apply div_le_div_of_nonneg_right _ hr_pos.le
        exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le
      have h2 : (r - 1) * Real.pi / r = Real.pi - Real.pi / r := by
        field_simp [hr_pos.ne']
      linarith
    have hpi_r_pos : 0 < Real.pi / r := div_pos Real.pi_pos hr_pos
    have hpi_r_lt : Real.pi / r < Real.pi / 2 := by
      apply div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
    have hsin_pi_r : 2 / r < Real.sin (Real.pi / r) := by
      have hJ := sin_gt_jordan_strict hpi_r_pos hpi_r_lt
      have heq : (2 / Real.pi) * (Real.pi / r) = 2 / r := by
        field_simp [Real.pi_ne_zero, hr_pos.ne']
      linarith
    have hsin_le_sinθ : Real.sin (Real.pi / r) ≤ Real.sin θ := by
      by_cases hhalf : θ ≤ Real.pi / 2
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhalf hcase.le
      · push Not at hhalf
        have hsym : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
        rw [hsym]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    have h2_lt : 2 < r * Real.sin θ := by
      have := mul_lt_mul_of_pos_left (lt_of_lt_of_le hsin_pi_r hsin_le_sinθ) hr_pos
      have heq : r * (2 / r) = 2 := by field_simp [hr_pos.ne']
      linarith
    have habs : |Real.sin (r * θ)| ≤ 1 := Real.abs_sin_le_one (r * θ)
    linarith

theorem stopped_sine_domination
    {j : ℕ} (hj : 2 ≤ j) {r θ : ℝ}
    (hr : 2 * (j : ℝ) - 1 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (j : ℝ) * Real.pi / r) :
    |Real.sin (r * θ)| ≤ r * Real.sin θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · simp
  · exact (stopped_sine_domination_strict hj hr hpos hθ1).le

theorem prufer_subsolution_algebra
    {V k r θ : ℝ} (hV : 0 ≤ V) (hk : 0 < k) (hr : 1 ≤ r)
    (hsine : |Real.sin (r * θ)| ≤ r * |Real.sin θ|) :
    r * (k - (V / k) * Real.sin θ ^ 2) ≤ r * k - (V / (r * k)) * Real.sin (r * θ) ^ 2 := by
  have hr_pos : 0 < r := by linarith
  have hsq : Real.sin (r * θ) ^ 2 ≤ r ^ 2 * Real.sin θ ^ 2 := by
    calc
      Real.sin (r * θ) ^ 2 = |Real.sin (r * θ)| ^ 2 := (sq_abs _).symm
      _ ≤ (r * |Real.sin θ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsine 2
      _ = r ^ 2 * Real.sin θ ^ 2 := by rw [mul_pow, sq_abs]
  have hcoeff : 0 ≤ V / (r * k) := div_nonneg hV (mul_pos hr_pos hk).le
  have hmul := mul_le_mul_of_nonneg_left hsq hcoeff
  have hid1 : (V / (r * k)) * (r ^ 2 * Real.sin θ ^ 2) = r * ((V / k) * Real.sin θ ^ 2) := by
    field_simp [hr_pos.ne', hk.ne']
  linarith

private lemma arctan_lt_of_lt {a b : ℝ} (hab : a < b) : Real.arctan a < Real.arctan b := by
  apply strictMono_of_deriv_pos (fun x => ?_) hab
  rw [(Real.hasDerivAt_arctan x).deriv]
  positivity

private lemma arctan_gt_div_one_add_sq {x : ℝ} (hx : 0 < x) :
    x / (1 + x ^ 2) < Real.arctan x := by
  let g : ℝ → ℝ := fun t => Real.arctan t - t / (1 + t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
    intro t
    have hpos : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have h1 := Real.hasDerivAt_arctan t
    have h2 := (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)) hpos
    have hsub := h1.sub h2
    convert hsub using 1
    · ext y; rfl
    · simp only [Pi.add_apply, Pi.pow_apply, id_eq]; field_simp [hpos]; ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · refine Real.continuous_arctan.continuousOn.sub ?_
      exact continuousOn_id.div (continuousOn_const.add (continuousOn_id.pow 2))
        (fun t _ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)))
    · intro t ht
      have ht' : 0 < t := by simpa [interior_Ici] using ht
      rw [(hderiv t).deriv]
      positivity
  have hgx := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  dsimp [g] at hgx
  simp only [Real.arctan_zero, zero_div, sub_zero] at hgx
  linarith

private lemma envelopeG_strictMono_r {j : ℕ} {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    StrictMonoOn (fun r => envelopeG j b k r) (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · refine ((continuous_id.mul continuous_const).sub continuous_const |>.sub
      (Real.continuous_arctan.comp ((continuous_id.mul continuous_const).div_const b))).continuousOn
  · intro r hr
    have hr1 : 1 < r := by simpa [interior_Ici] using hr
    have hpos_x : 0 < k / b := div_pos hk hb
    have hderiv : HasDerivAt (fun t => envelopeG j b k t)
        (envelopeF b k - (k / b) / (1 + (r * k / b) ^ 2)) r := by
      have h1 := ((hasDerivAt_id r).mul_const (envelopeF b k)).sub_const (((j : ℝ) - 1) * Real.pi)
      have h2_in := ((hasDerivAt_id r).mul_const k).div_const b
      have h2 := (Real.hasDerivAt_arctan (r * k / b)).comp r h2_in
      convert h1.sub h2 using 1
      · ext y; dsimp [envelopeG, envelopeF]
      · simp; ring
    rw [hderiv.deriv]
    have hden : 1 + (k / b) ^ 2 < 1 + (r * k / b) ^ 2 := by
      have h1 : k / b < r * (k / b) := lt_mul_of_one_lt_left hpos_x hr1
      have h2 : (k / b) ^ 2 < (r * k / b) ^ 2 := by
        have : r * k / b = r * (k / b) := by ring
        rw [this]
        nlinarith [sq_nonneg (k / b), hpos_x]
      linarith
    have hdiv : (k / b) / (1 + (r * k / b) ^ 2) < (k / b) / (1 + (k / b) ^ 2) :=
      div_lt_div_of_pos_left hpos_x (by positivity) hden
    have harctan := arctan_gt_div_one_add_sq hpos_x
    dsimp [envelopeF]
    linarith

theorem envelope_G_at_2j_sub_1_neg
    {j : ℕ} (hj : 2 ≤ j) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    envelopeG j b k (2 * (j : ℝ) - 1) < 0 := by
  let m : ℝ := 2 * (j : ℝ) - 1
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hm_gt1 : 1 < m := by dsimp [m]; linarith
  let h : ℝ → ℝ := fun x => m * Real.arctan x - Real.arctan (m * x)
  have hderiv : ∀ x : ℝ, HasDerivAt h (m / (1 + x ^ 2) - m / (1 + (m * x) ^ 2)) x := by
    intro x
    have h1 := (Real.hasDerivAt_arctan x).const_mul m
    have h2 := (Real.hasDerivAt_arctan (m * x)).comp x ((hasDerivAt_id x).const_mul m)
    convert h1.sub h2 using 1
    · ext y; dsimp [h]
    · simp; ring
  have hmono : StrictMonoOn h (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact ((continuous_const.mul Real.continuous_arctan).sub
        (Real.continuous_arctan.comp (continuous_const.mul continuous_id))).continuousOn
    · intro x hx
      have hx_pos : 0 < x := by simpa [interior_Ici] using hx
      rw [(hderiv x).deriv]
      have hden : 1 + x ^ 2 < 1 + (m * x) ^ 2 := by
        have : x < m * x := lt_mul_of_one_lt_left hx_pos hm_gt1
        nlinarith
      have hdiv : m / (1 + (m * x) ^ 2) < m / (1 + x ^ 2) :=
        div_lt_div_of_pos_left (by linarith) (by positivity) hden
      linarith
  have hlim : Filter.Tendsto h Filter.atTop (nhds (((j : ℝ) - 1) * Real.pi)) := by
    have ht1 : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto (fun x => Real.arctan (m * x)) Filter.atTop (nhds (Real.pi / 2)) :=
      ht1.comp (Filter.tendsto_id.const_mul_atTop (by linarith))
    have heq : m * (Real.pi / 2) - Real.pi / 2 = ((j : ℝ) - 1) * Real.pi := by
      dsimp [m]; ring
    rw [← heq]
    exact (ht1.const_mul m).sub ht2
  have hx0 : 0 < k / b := div_pos hk hb
  have h_lt : h (k / b) < ((j : ℝ) - 1) * Real.pi := by
    have h_le : ∀ y : ℝ, 0 ≤ y → h y ≤ ((j : ℝ) - 1) * Real.pi := by
      intro y hy
      have hev : ∀ᶠ z in Filter.atTop, h y ≤ h z := by
        rw [Filter.eventually_atTop]
        refine ⟨y, fun z hz => hmono.monotoneOn (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (by linarith)) hz⟩
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
    have hy : h (k / b) < h (k / b + 1) :=
      hmono (Set.mem_Ici.mpr hx0.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    linarith [h_le (k / b + 1) (by linarith)]
  dsimp [envelopeG, envelopeF]
  have hmul_eq : m * k / b = m * (k / b) := by ring
  dsimp [h] at h_lt
  rw [hmul_eq]
  linarith

theorem envelope_exists_unique
    {j : ℕ} (hj : 2 ≤ j) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    ∃! r : ℝ, 2 * (j : ℝ) - 1 < r ∧ envelopeG j b k r = 0 := by
  let r₀ : ℝ := 2 * (j : ℝ) - 1
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hr₀_ge3 : 3 ≤ r₀ := by dsimp [r₀]; linarith
  have hneg : envelopeG j b k r₀ < 0 := envelope_G_at_2j_sub_1_neg hj hb hk
  have hFpos : 0 < envelopeF b k := Real.arctan_pos.mpr (div_pos hk hb)
  let R : ℝ := max (r₀ + 1) ((((j : ℝ) - 1) * Real.pi + Real.pi / 2 + 1) / envelopeF b k)
  have hR_gt : r₀ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < envelopeG j b k R := by
    have hF_ub : envelopeF b (R * k) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have h1 : (((j : ℝ) - 1) * Real.pi + Real.pi / 2 + 1) / envelopeF b k ≤ R := le_max_right _ _
    have h2 : ((j : ℝ) - 1) * Real.pi + Real.pi / 2 + 1 ≤ R * envelopeF b k :=
      (div_le_iff₀ hFpos).mp h1
    dsimp [envelopeG]
    linarith
  have hcont : ContinuousOn (fun r => envelopeG j b k r) (Set.Icc r₀ R) := by
    refine ((continuous_id.mul continuous_const).sub continuous_const |>.sub
      (Real.continuous_arctan.comp ((continuous_id.mul continuous_const).div_const b))).continuousOn
  have hivt := intermediate_value_Icc hR_gt.le hcont
  obtain ⟨r_sol, hr_mem, hr_eq⟩ := hivt ⟨hneg.le, hR_pos.le⟩
  have hr_gt : r₀ < r_sol := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨r_sol, ⟨hr_gt, hr_eq⟩, ?_⟩
  rintro r' ⟨hr'_gt, hr'_eq⟩
  have hmono := envelopeG_strictMono_r (j := j) hb hk
  rcases lt_trichotomy r' r_sol with hlt | rfl | hgt
  · have := hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hlt
    linarith
  · rfl
  · have := hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hgt
    linarith

theorem envelope_strict_antitone
    {j : ℕ} (hj : 2 ≤ j) {b k₁ k₂ r₁ r₂ : ℝ}
    (hb : 0 < b) (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hr₁ : 2 * (j : ℝ) - 1 < r₁) (hr₂ : 2 * (j : ℝ) - 1 < r₂)
    (hG₁ : envelopeG j b k₁ r₁ = 0) (hG₂ : envelopeG j b k₂ r₂ = 0) :
    r₂ < r₁ := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hr₂_gt1 : 1 < r₂ := by linarith
  let hk_fn : ℝ → ℝ := fun k => envelopeG j b k r₂
  have hk_deriv : ∀ k : ℝ, HasDerivAt hk_fn (r₂ / b * (1 / (1 + (k / b) ^ 2) - 1 / (1 + (r₂ * k / b) ^ 2))) k := by
    intro k
    have h1 := ((Real.hasDerivAt_arctan (k / b)).comp k ((hasDerivAt_id k).div_const b)).const_mul r₂
    have h2 := (Real.hasDerivAt_arctan (r₂ * k / b)).comp k (((hasDerivAt_id k).const_mul r₂).div_const b)
    convert (h1.sub_const (((j : ℝ) - 1) * Real.pi)).sub h2 using 1
    · ext y; dsimp [hk_fn, envelopeG, envelopeF]
    · simp; ring
  have hk_mono : StrictMonoOn hk_fn (Set.Ici k₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici k₁)
    · refine ((continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const b))).sub
        continuous_const |>.sub
        (Real.continuous_arctan.comp ((continuous_const.mul continuous_id).div_const b))).continuousOn
    · intro k hk
      have hk_pos : 0 < k := by
        have : k₁ < k := by simpa [interior_Ici] using hk
        linarith
      rw [(hk_deriv k).deriv]
      have hden : 1 + (k / b) ^ 2 < 1 + (r₂ * k / b) ^ 2 := by
        have h1 : k / b < r₂ * (k / b) := lt_mul_of_one_lt_left (div_pos hk_pos hb) hr₂_gt1
        have h2 : r₂ * k / b = r₂ * (k / b) := by ring
        rw [h2]
        nlinarith [div_pos hk_pos hb]
      have hdiv : 1 / (1 + (r₂ * k / b) ^ 2) < 1 / (1 + (k / b) ^ 2) :=
        div_lt_div_of_pos_left one_pos (by positivity) hden
      have hr₂b : 0 < r₂ / b := div_pos (by linarith) hb
      exact mul_pos hr₂b (sub_pos.mpr hdiv)
  have hGk₁_lt : envelopeG j b k₁ r₂ < envelopeG j b k₂ r₂ :=
    hk_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk₁₂.le) hk₁₂
  rw [hG₂] at hGk₁_lt
  rw [← hG₁] at hGk₁_lt
  have hrmono := envelopeG_strictMono_r (j := j) hb hk₁
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith
  · have := hrmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hlt
    linarith

theorem residual_length_sub_one
    {b k_free k : ℝ} (hb : 0 < b) (hkf : 0 < k_free)
    (hfree : envelopeF b k_free = k_free) (hk : k_free < k) :
    0 < envelopeF b k / k ∧ envelopeF b k / k < 1 := by
  have hk_pos : 0 < k := by linarith
  have hF_pos : 0 < envelopeF b k := Real.arctan_pos.mpr (div_pos hk_pos hb)
  refine ⟨div_pos hF_pos hk_pos, ?_⟩
  rw [div_lt_one hk_pos]
  let q : ℝ → ℝ := fun x => Real.arctan (x / b) / x
  have hq_deriv : ∀ x : ℝ, x ≠ 0 → HasDerivAt q
      ((x / b / (1 + (x / b) ^ 2) - Real.arctan (x / b)) / x ^ 2) x := by
    intro x hx
    have ha := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hd := ha.div (hasDerivAt_id x) hx
    convert hd using 1
    · ext y; rfl
    · simp only [Function.comp_apply, id_eq, div_eq_mul_inv]; field_simp [hx, hb.ne']
  have hq_anti : StrictAntiOn q (Set.Ici k_free) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici k_free)
    · exact (Real.continuous_arctan.comp (continuous_id.div_const b)).continuousOn.div
        continuousOn_id (fun x hx => by have : k_free ≤ x := hx; linarith)
    · intro x hx
      have hx_gt : k_free < x := by simpa [interior_Ici] using hx
      have hx_pos : 0 < x := by linarith
      rw [(hq_deriv x hx_pos.ne').deriv]
      have harc := arctan_gt_div_one_add_sq (div_pos hx_pos hb)
      exact div_neg_of_neg_of_pos (sub_neg.mpr harc) (sq_pos_of_pos hx_pos)
  have hq_lt : q k < q k_free := hq_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk.le) hk
  have hq_free : q k_free = 1 := by
    dsimp [q]
    dsimp [envelopeF] at hfree
    rw [hfree, div_self hkf.ne']
  rw [hq_free] at hq_lt
  dsimp [q, envelopeF] at hq_lt ⊢
  exact (div_lt_one hk_pos).mp hq_lt

theorem envelope_limit_at_infty
    {j : ℕ} (hj : 2 ≤ j) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ k r : ℝ, K₀ ≤ k → 2 * (j : ℝ) - 1 < r →
      envelopeG j b k r = 0 → r < 2 * (j : ℝ) - 1 + ε := by
  let r₀ : ℝ := 2 * (j : ℝ) - 1 + ε
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hr₀_gt1 : 1 < r₀ := by dsimp [r₀]; linarith
  have h_arc : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hdiv : Filter.Tendsto (fun k : ℝ => k / b) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const (inv_pos.mpr hb)
  have ht1 : Filter.Tendsto (fun k => envelopeF b k) Filter.atTop (nhds (Real.pi / 2)) :=
    h_arc.comp hdiv
  have hdiv2 : Filter.Tendsto (fun k : ℝ => r₀ * k / b) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (Filter.tendsto_id.const_mul_atTop (by linarith)).atTop_mul_const (inv_pos.mpr hb)
  have ht2 : Filter.Tendsto (fun k => envelopeF b (r₀ * k)) Filter.atTop (nhds (Real.pi / 2)) :=
    h_arc.comp hdiv2
  have hG_tend : Filter.Tendsto (fun k => envelopeG j b k r₀) Filter.atTop (nhds (ε * (Real.pi / 2))) := by
    have heq : r₀ * (Real.pi / 2) - ((j : ℝ) - 1) * Real.pi - Real.pi / 2 = ε * (Real.pi / 2) := by
      dsimp [r₀]; ring
    rw [← heq]
    exact ((ht1.const_mul r₀).sub tendsto_const_nhds).sub ht2
  have hpos_lim : 0 < ε * (Real.pi / 2) := mul_pos hε (by positivity)
  have hev := (hG_tend.eventually (lt_mem_nhds hpos_lim)).and (Filter.eventually_ge_atTop (1 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K₀, hK₀⟩ := hev
  refine ⟨max K₀ 1, by positivity, ?_⟩
  intro k r hk hr hG
  have hk_ge : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : 0 < k := by linarith [le_max_right K₀ 1]
  have hGr₀_pos : 0 < envelopeG j b k r₀ := (hK₀ k hk_ge).1
  have hmono := envelopeG_strictMono_r (j := j) hb hk_pos
  by_contra hle
  push Not at hle
  have hge : envelopeG j b k r₀ ≤ envelopeG j b k r :=
    hmono.monotoneOn (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hle
  rw [hG] at hge
  linarith

theorem phase_transition_alpha_pos_strict
    {j : ℕ} (hj : 2 ≤ j) {α k : ℝ} (hα : 0 < α) (hk : 0 < k) :
    ((j : ℝ) - 1) * Real.pi + Real.pi / 2 + Real.arctan (α / ((2 * (j : ℝ) - 1) * k)) <
      (2 * (j : ℝ) - 1) * (Real.pi / 2 + Real.arctan (α / k)) := by
  have hj_real : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hm : (3 : ℝ) ≤ 2 * (j : ℝ) - 1 := by linarith
  have harg1 : α / ((2 * (j : ℝ) - 1) * k) < α / k := by
    apply div_lt_div_of_pos_left hα hk
    exact lt_mul_of_one_lt_left hk (by linarith)
  have harctan_lt : Real.arctan (α / ((2 * (j : ℝ) - 1) * k)) < Real.arctan (α / k) :=
    arctan_lt_of_lt harg1
  have harctan_pos : 0 < Real.arctan (α / k) :=
    Real.arctan_pos.mpr (div_pos hα hk)
  have hscale : Real.arctan (α / k) < (2 * (j : ℝ) - 1) * Real.arctan (α / k) :=
    lt_mul_of_one_lt_left harctan_pos (by linarith)
  have hpi : ((j : ℝ) - 1) * Real.pi + Real.pi / 2 = (2 * (j : ℝ) - 1) * (Real.pi / 2) := by
    ring
  linarith

end MixedDR
