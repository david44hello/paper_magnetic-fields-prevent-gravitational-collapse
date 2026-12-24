/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Reflection at a plane and polarization of a function -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The reflection at the plane `⟪x, n⟫ = c`, for a unit vector `n`. -/
def planeRefl (n : E3) (c : ℝ) (x : E3) : E3 := x - (2 * (⟪x, n⟫ - c)) • n

/-- The polarization of `f` at the plane `⟪x, n⟫ = c`: of the two values at a point and at its mirror image, the larger one goes to the side
`⟪x, n⟫ ≤ c`. -/
def polarize (n : E3) (c : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  if ⟪x, n⟫ ≤ c then max (f x) (f (planeRefl n c x)) else min (f x) (f (planeRefl n c x))

/-- The functions that share the bounds of `f`: the Lipschitz constant `K`, the support in the ball of radius `r`, the volumes of the
superlevel sets of `f`, and the bound `D` for the Dirichlet integral. -/
structure InClass (f : E3 → ℝ) (K : ℝ≥0) (r D : ℝ) (g : E3 → ℝ) : Prop where
  lip : LipschitzWith K g
  nonneg : ∀ x, 0 ≤ g x
  supp : ∀ x, r < ‖x‖ → g x = 0
  vol : ∀ s, 0 < s → volume {x | s < g x} = volume {x | s < f x}
  energy : ∫ x, ‖fderiv ℝ g x‖ ^ 2 ≤ D

variable {n : E3} {c : ℝ}

theorem inner_planeRefl (hn : ‖n‖ = 1) (x : E3) : ⟪planeRefl n c x, n⟫ = 2 * c - ⟪x, n⟫ := by
  rw [planeRefl, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

theorem planeRefl_planeRefl (hn : ‖n‖ = 1) (x : E3) : planeRefl n c (planeRefl n c x) = x := by
  have h := inner_planeRefl (c := c) hn x
  rw [planeRefl, h, planeRefl]
  module

theorem norm_planeRefl_sq (hn : ‖n‖ = 1) (x : E3) : ‖planeRefl n c x‖ ^ 2 = ‖x‖ ^ 2 + 4 * c * (c - ⟪x, n⟫) := by
  rw [planeRefl, norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem planeRefl_isometry (hn : ‖n‖ = 1) : Isometry (planeRefl n c) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h : planeRefl n c x - planeRefl n c y = (x - y) - (2 * ⟪x - y, n⟫) • n := by
    rw [planeRefl, planeRefl, inner_sub_left]
    module
  rw [h, norm_sub_sq_real, real_inner_smul_right, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- The reflection as an isometry of space onto itself. -/
def planeReflEquiv (n : E3) (c : ℝ) (hn : ‖n‖ = 1) : E3 ≃ᵢ E3 :=
  ⟨⟨planeRefl n c, planeRefl n c, planeRefl_planeRefl hn, planeRefl_planeRefl hn⟩, planeRefl_isometry hn⟩

theorem planeRefl_measurePreserving (hn : ‖n‖ = 1) : MeasurePreserving (planeRefl n c) volume volume := by
  have h0 : planeReflEquiv n 0 hn 0 = 0 := by
    change planeRefl n 0 0 = 0
    simp [planeRefl]
  have h1 := ((planeReflEquiv n 0 hn).toRealLinearIsometryEquivOfMapZero h0).measurePreserving
  have h2 := (measurePreserving_add_right volume ((2 * c) • n)).comp h1
  have h3 : planeRefl n c = (fun x => x + (2 * c) • n) ∘ ((planeReflEquiv n 0 hn).toRealLinearIsometryEquivOfMapZero h0) := by
    funext x
    change planeRefl n c x = planeRefl n 0 x + (2 * c) • n
    simp only [planeRefl]
    module
  rw [h3]
  exact h2

/-- For two different points of different norm there is a plane that has the origin strictly on the side of the nearer point, and whose
reflection exchanges the two points. -/
theorem exists_planeRefl_swap {x y : E3} (h : ‖x‖ < ‖y‖) : ∃ n : E3, ∃ c : ℝ, ‖n‖ = 1 ∧ 0 < c ∧ ⟪x, n⟫ < c ∧ planeRefl n c x = y := by
  have hxy : y - x ≠ 0 := sub_ne_zero.2 fun h' => by simp [h'] at h
  have hd : 0 < ‖y - x‖ := norm_pos_iff.2 hxy
  have hsq : ‖x‖ ^ 2 < ‖y‖ ^ 2 := pow_lt_pow_left₀ h (norm_nonneg x) two_ne_zero
  have h1 : ⟪x, y - x⟫ = (‖y‖ ^ 2 - ‖x‖ ^ 2 - ‖y - x‖ ^ 2) / 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  refine ⟨‖y - x‖⁻¹ • (y - x), (‖y‖ ^ 2 - ‖x‖ ^ 2) / (2 * ‖y - x‖), ?_, by have := sub_pos.2 hsq; positivity, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']
  · rw [real_inner_smul_right, h1, inv_mul_eq_div, div_lt_div_iff₀ hd (by positivity)]
    nlinarith [pow_pos hd 3]
  · rw [planeRefl, real_inner_smul_right, h1, smul_smul]
    have h2 : 2 * (‖y - x‖⁻¹ * ((‖y‖ ^ 2 - ‖x‖ ^ 2 - ‖y - x‖ ^ 2) / 2) - (‖y‖ ^ 2 - ‖x‖ ^ 2) / (2 * ‖y - x‖)) * ‖y - x‖⁻¹ = -1 := by
      field_simp
      ring
    rw [h2]
    module

end MagneticThreshold

end
