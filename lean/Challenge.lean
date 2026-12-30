import Mathlib

namespace MixedDR

noncomputable def envelopeF (b k : ℝ) : ℝ :=
  Real.arctan (k / b)

noncomputable def envelopeG (j : ℕ) (b k r : ℝ) : ℝ :=
  r * envelopeF b k - ((j : ℝ) - 1) * Real.pi - envelopeF b (r * k)

theorem stopped_sine_domination
    {j : ℕ} (hj : 2 ≤ j) {r θ : ℝ}
    (hr : 2 * (j : ℝ) - 1 ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (j : ℝ) * Real.pi / r) :
    |Real.sin (r * θ)| ≤ r * Real.sin θ := by
  sorry

theorem stopped_sine_domination_strict
    {j : ℕ} (hj : 2 ≤ j) {r θ : ℝ}
    (hr : 2 * (j : ℝ) - 1 ≤ r)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ (j : ℝ) * Real.pi / r) :
    |Real.sin (r * θ)| < r * Real.sin θ := by
  sorry

theorem prufer_subsolution_algebra
    {V k r θ : ℝ} (hV : 0 ≤ V) (hk : 0 < k) (hr : 1 ≤ r)
    (hsine : |Real.sin (r * θ)| ≤ r * |Real.sin θ|) :
    r * (k - (V / k) * Real.sin θ ^ 2) ≤ r * k - (V / (r * k)) * Real.sin (r * θ) ^ 2 := by
  sorry

theorem envelope_G_at_2j_sub_1_neg
    {j : ℕ} (hj : 2 ≤ j) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    envelopeG j b k (2 * (j : ℝ) - 1) < 0 := by
  sorry

theorem envelope_exists_unique
    {j : ℕ} (hj : 2 ≤ j) {b k : ℝ} (hb : 0 < b) (hk : 0 < k) :
    ∃! r : ℝ, 2 * (j : ℝ) - 1 < r ∧ envelopeG j b k r = 0 := by
  sorry

theorem envelope_strict_antitone
    {j : ℕ} (hj : 2 ≤ j) {b k₁ k₂ r₁ r₂ : ℝ}
    (hb : 0 < b) (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂)
    (hr₁ : 2 * (j : ℝ) - 1 < r₁) (hr₂ : 2 * (j : ℝ) - 1 < r₂)
    (hG₁ : envelopeG j b k₁ r₁ = 0) (hG₂ : envelopeG j b k₂ r₂ = 0) :
    r₂ < r₁ := by
  sorry

theorem residual_length_sub_one
    {b k_free k : ℝ} (hb : 0 < b) (hkf : 0 < k_free)
    (hfree : envelopeF b k_free = k_free) (hk : k_free < k) :
    0 < envelopeF b k / k ∧ envelopeF b k / k < 1 := by
  sorry

theorem envelope_limit_at_infty
    {j : ℕ} (hj : 2 ≤ j) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ k r : ℝ, K₀ ≤ k → 2 * (j : ℝ) - 1 < r →
      envelopeG j b k r = 0 → r < 2 * (j : ℝ) - 1 + ε := by
  sorry

theorem phase_transition_alpha_pos_strict
    {j : ℕ} (hj : 2 ≤ j) {α k : ℝ} (hα : 0 < α) (hk : 0 < k) :
    ((j : ℝ) - 1) * Real.pi + Real.pi / 2 + Real.arctan (α / ((2 * (j : ℝ) - 1) * k)) <
      (2 * (j : ℝ) - 1) * (Real.pi / 2 + Real.arctan (α / k)) := by
  sorry

end MixedDR
