/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.CapacityMass
public import MagneticThreshold.Proofs.CapacityBall
public import MagneticThreshold.Proofs.CapacityCurve

/-! # A bound for the energy excludes that mass gathers -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The mass in a ball. -/
theorem mass_ball_le {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) (x : E3) {R : ℝ} (hR : 0 < R) :
    ∫ y in Metric.closedBall x R, ρ y ≤ √(2 * R * |gravEnergy G ρ| / G) := by
  have h := mass_le_capacity hG hρ (isCompact_closedBall x R)
  rwa [prove_newtonCapacity_closedBall x hR] at h

theorem noGathering_of_bound {G C : ℝ} (hG : 0 < G) {I : Set ℝ} {ρ : ℝ → E3 → ℝ} (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hC : ∀ t ∈ I, |gravEnergy G (ρ t)| ≤ C) : NoGathering I ρ := by
  have hC' : ∀ t ∈ I, |gravEnergy G (ρ t)| ≤ |C| + 1 := fun t ht => (hC t ht).trans ((le_abs_self C).trans (by linarith))
  constructor
  · intro m hm
    refine ⟨G * m ^ 2 / (4 * (|C| + 1)), by positivity, fun t ht x => ?_⟩
    refine (mass_ball_le hG (hρ t ht) x (by positivity)).trans_lt ?_
    rw [Real.sqrt_lt' hm, div_lt_iff₀ hG]
    have h1 : 2 * (G * m ^ 2 / (4 * (|C| + 1))) * |gravEnergy G (ρ t)| ≤ 2 * (G * m ^ 2 / (4 * (|C| + 1))) * (|C| + 1) :=
      mul_le_mul_of_nonneg_left (hC' t ht) (by positivity)
    have h2 : 2 * (G * m ^ 2 / (4 * (|C| + 1))) * (|C| + 1) = G * m ^ 2 / 2 := by
      field_simp
      ring
    nlinarith [mul_pos hG (pow_pos hm 2)]
  · intro γ hγ m hm
    obtain ⟨φ, r, hr, hφ, h₀, h₁, hE⟩ := curve_energy_small hγ (ε := Real.pi * G * m ^ 2 / (|C| + 1)) (by positivity)
    refine ⟨r, hr, fun t ht => ?_⟩
    refine (mass_le_test hG (hρ t ht) hφ h₀ Metric.isClosed_cthickening.measurableSet h₁).trans_lt ?_
    rw [Real.sqrt_lt' hm, div_lt_iff₀ hG]
    have h2 : 1 / (2 * Real.pi) * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) * |gravEnergy G (ρ t)| ≤
        1 / (2 * Real.pi) * (Real.pi * G * m ^ 2 / (|C| + 1)) * (|C| + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) (hC' t ht) (abs_nonneg _) (by positivity)
    have h3 : 1 / (2 * Real.pi) * (Real.pi * G * m ^ 2 / (|C| + 1)) * (|C| + 1) = G * m ^ 2 / 2 := by
      field_simp
    nlinarith [mul_pos hG (pow_pos hm 2)]

end MagneticThreshold

end
