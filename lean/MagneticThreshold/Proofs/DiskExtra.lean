/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The reflection at the plane: the horizontal components of the gravitational field are even, the vertical one is odd. So the forces across the plane cancel, and in the plane
outside the disk the magnetic pressure is the same on both sides. -/
theorem prove_disk_reflection (G M a : ℝ) (ξ : E2) (z : ℝ) :
    (∀ i : Fin 2, diskGrav G M a (overPoint ξ (-z)) (Fin.castSucc i) = diskGrav G M a (overPoint ξ z) (Fin.castSucc i)) ∧
      diskGrav G M a (overPoint ξ (-z)) 2 = -diskGrav G M a (overPoint ξ z) 2 ∧ (z ≠ 0 → ∀ lam : ℝ,
      ‖diskMag G lam M a (overPoint ξ (-z))‖ = ‖diskMag G lam M a (overPoint ξ z)‖) := by
  let S : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ez)ᗮ.reflection
  have hez : ‖(ez : E3)‖ = 1 := by simp [ez]
  have hS : ∀ w : E3, S w = w - (2 * w 2) • ez := by
    intro w
    have h1 : ⟪(ez : E3), w⟫ = w 2 := by simp [ez, EuclideanSpace.inner_single_left]
    simp only [S]
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hez, h1]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  have hS0 : ∀ (w : E3) (i : Fin 2), S w (Fin.castSucc i) = w (Fin.castSucc i) := by
    intro w i
    rw [hS]
    fin_cases i <;> simp [ez]
  have hS2 : ∀ w : E3, S w 2 = -w 2 := by
    intro w
    rw [hS]
    simp [ez]
    ring
  have hpt : ∀ η : E2, overPoint ξ (-z) - overPoint η 0 = S (overPoint ξ z - overPoint η 0) := by
    intro η
    rw [hS]
    ext i
    fin_cases i
    · simp [overPoint, ez]
    · simp [overPoint, ez]
    · simp [overPoint, ez]
      ring
  have hg : diskGrav G M a (overPoint ξ (-z)) = S (diskGrav G M a (overPoint ξ z)) := by
    unfold diskGrav
    rw [S.map_smul]
    congr 1
    have h3 := S.toContinuousLinearEquiv.integral_comp_comm (μ := (volume : Measure E2)) fun η : E2 =>
      (diskSurface M a η / ‖overPoint ξ z - overPoint η 0‖ ^ 3) • (overPoint ξ z - overPoint η 0)
    refine Eq.trans ?_ h3
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [hpt η, S.norm_map]
    exact (S.map_smul _ _).symm
  refine ⟨fun i => by rw [hg, hS0], by rw [hg, hS2], fun hz lam => ?_⟩
  have h2 : ∀ y : ℝ, (overPoint ξ y) 2 = y := fun y => rfl
  unfold diskMag
  rw [norm_smul, norm_smul, hg, S.norm_map, h2, h2, Real.sign_neg, neg_div, neg_neg, norm_neg]

/-- All parts of the disk, moved by the change of scale `ξ ↦ ξ a / a₀`, have the acceleration that the force per mass `-k x / a³` gives at their place `x`, exactly if `a'' = -k / a²`. -/
theorem prove_disk_equation_of_motion {k a₀ a a₂ : ℝ} (ha₀ : 0 < a₀) (ha : 0 < a) :
    (∀ ξ : E2, ‖ξ‖ < a₀ → ∀ i : Fin 2, ξ i * (a₂ / a₀) = -k * (ξ i * (a / a₀)) / a ^ 3) ↔ a₂ = -k / a ^ 2 := by
  constructor
  · intro h
    have hn : ‖(EuclideanSpace.single 0 (a₀ / 2) : E2)‖ < a₀ := by
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h1 : a₀ / 2 * (a₂ / a₀) = -k * (a₀ / 2 * (a / a₀)) / a ^ 3 := by simpa using h (EuclideanSpace.single 0 (a₀ / 2)) hn 0
    field_simp at h1 ⊢
    linarith
  · rintro rfl ξ - i
    field_simp

end MagneticThreshold

end
