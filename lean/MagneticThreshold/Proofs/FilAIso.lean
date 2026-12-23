/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass

/-! # Step 6: one isolated scale -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem lineLabel_lipschitz (B₀ : ℝ) {X Y : E2 → E2} (h : IsDeformation X Y) : ∃ K : ℝ≥0, LipschitzWith K (lineLabel B₀ Y) := by
  obtain ⟨K, hK⟩ := h.lipschitz_inv
  refine ⟨‖B₀‖₊ * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [lineLabel, lineLabel, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ?_ (hK.dist_le_mul x y)
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (Y x - Y y) 0

/-- Every line that meets the disk goes to infinity, so it meets the circle. -/
theorem line_meets_circle {X Y : E2 → E2} (h : IsDeformation X Y) (B₀ : ℝ) {x z : E2} {s : ℝ} (hz : z ∈ Metric.ball x s) :
    ∃ w ∈ Metric.sphere x s, lineLabel B₀ Y w = lineLabel B₀ Y z := by
  obtain ⟨K, hK⟩ := h.lipschitz_inv
  obtain ⟨K', hK'⟩ := h.lipschitz
  let γ : ℝ → E2 := fun t => X (Y z + t • ey)
  have hγ : Continuous γ := hK'.continuous.comp (by fun_prop)
  have h0 : γ 0 = z := by simp [γ, h.right_inv z]
  have hlab : ∀ t, lineLabel B₀ Y (γ t) = lineLabel B₀ Y z := by
    intro t
    simp only [lineLabel, γ]
    rw [h.left_inv]
    simp [ey]
  have hfar : ∀ t : ℝ, |t| ≤ K * dist (γ t) z := by
    intro t
    have h1 := hK.dist_le_mul (γ t) z
    have h2 : dist (Y (γ t)) (Y z) = |t| := by
      simp only [γ]
      rw [h.left_inv, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ey]
      simp
    rwa [h2] at h1
  have hs : 0 < s := dist_nonneg.trans_lt hz
  let g : ℝ → ℝ := fun t => dist (γ t) x
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 < s := by simp only [g, h0]; exact hz
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ s ≤ g T := by
    refine ⟨K * (2 * s) + 1, by positivity, ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 := hfar (K * (2 * s) + 1)
    rw [abs_of_nonneg (by positivity)] at h1
    have h2 : dist (γ (K * (2 * s) + 1)) z ≤ 2 * s := by
      have h3 := dist_triangle_right (γ (K * (2 * s) + 1)) z x
      have h4 : dist z x < s := hz
      have h5 : dist (γ (K * (2 * s) + 1)) x < s := hcon
      linarith
    have h3 : (K : ℝ) * dist (γ (K * (2 * s) + 1)) z ≤ K * (2 * s) := by gcongr
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT0 hg.continuousOn ⟨hg0.le, hT⟩
  exact ⟨γ t, ht, hlab t⟩

theorem iso_scale {G cs B₀ δ : ℝ} (hG : 0 < G) (hδ : δ ≤ 1 / 2) {μ : ℝ → ℝ}
    (hmargin : ∀ p q : ℝ, p ≤ q →
      G * bundleMass μ p q ^ 2 ≤ (1 - δ) * ((q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q))
    {ρ : E2 → ℝ} {B X Y : E2 → E2} (h : IsFilament B₀ μ ρ B X Y) (x : E2) {s : ℝ} (hs : 0 < s) :
    ∃ w₁ ∈ Metric.sphere x s, ∃ w₂ ∈ Metric.sphere x s,
      G * dm (massMeasure ρ) x (s / 4) ^ 2 ≤
        (1 - δ) * ((lineLabel B₀ Y w₁ - lineLabel B₀ Y w₂) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * dm (massMeasure ρ) x (s / 4)) := by
  obtain ⟨K, hK⟩ := lineLabel_lipschitz B₀ h.deformation
  have hc := hK.continuous
  have hcomp : IsCompact (Metric.closedBall x (s / 4)) := isCompact_closedBall x _
  have hne : (Metric.closedBall x (s / 4)).Nonempty := ⟨x, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z₁, hz₁, hmin⟩ := hcomp.exists_isMinOn hne hc.continuousOn
  obtain ⟨z₂, hz₂, hmax⟩ := hcomp.exists_isMaxOn hne hc.continuousOn
  have hsub : Metric.closedBall x (s / 4) ⊆ Metric.ball x s := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨w₁, hw₁, hl₁⟩ := line_meets_circle h.deformation B₀ (hsub hz₁)
  obtain ⟨w₂, hw₂, hl₂⟩ := line_meets_circle h.deformation B₀ (hsub hz₂)
  refine ⟨w₁, hw₁, w₂, hw₂, ?_⟩
  rw [hl₁, hl₂]
  set p := lineLabel B₀ Y z₁ with hp
  set q := lineLabel B₀ Y z₂ with hq
  have hpq : p ≤ q := hmin hz₂
  have hm := hmargin p q hpq
  have hle : dm (massMeasure ρ) x (s / 4) ≤ bundleMass μ p q := by
    rw [dm_mass h.nonneg h.integrable, bundleMass, ← h.load p q hpq]
    refine setIntegral_mono_set h.integrable.integrableOn (ae_of_all _ h.nonneg) ?_
    have hss : Metric.ball x (s / 4) ⊆ {x | lineLabel B₀ Y x ∈ Icc p q} := fun y hy =>
      ⟨hmin (Metric.ball_subset_closedBall hy), hmax (Metric.ball_subset_closedBall hy)⟩
    exact hss.eventuallyLE
  have h0 := dm_nonneg (massMeasure ρ) x (s / 4)
  set t := dm (massMeasure ρ) x (s / 4)
  set m := bundleMass μ p q
  have hD : 0 ≤ (1 - δ) * ((q - p) ^ 2 / (4 * Real.pi ^ 2)) := by
    have : 0 ≤ 1 - δ := by linarith
    positivity
  have hsq : (p - q) ^ 2 = (q - p) ^ 2 := by ring
  rw [hsq]
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hD
  -- the function `G t² - 2 (1 - δ) c² t` is convex and vanishes at 0
  have hm0 : 0 < m := h0.trans_le hle
  by_contra hcon
  push Not at hcon
  set D := (1 - δ) * ((q - p) ^ 2 / (4 * Real.pi ^ 2)) with hDdef
  have h1 : G * m ^ 2 ≤ D + 2 * (1 - δ) * cs ^ 2 * m := by rw [hDdef]; linarith
  have h2 : D + 2 * (1 - δ) * cs ^ 2 * t < G * t ^ 2 := by rw [hDdef]; linarith
  have h3 : 2 * (1 - δ) * cs ^ 2 < G * t := by
    by_contra h4
    push Not at h4
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hle hG.le, mul_nonneg (sub_nonneg.2 hle) h0.le, mul_nonneg (sub_nonneg.2 hle) hm0.le]

end FilA

end MagneticThreshold

end
