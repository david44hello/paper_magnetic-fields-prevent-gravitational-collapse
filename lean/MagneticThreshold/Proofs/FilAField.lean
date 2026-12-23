/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass

/-! # Step 7: the derivative of the label is bounded by the field -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem volume_ac_hausdorff : (volume : Measure E2) ≪ μH[2] := by
  have h : (Module.finrank ℝ E2 : ℝ) = 2 := by simp
  have := MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E2)
  rw [h] at this
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ _

theorem hausdorff_ac_volume : μH[2] ≪ (volume : Measure E2) := by
  have h : (Module.finrank ℝ E2 : ℝ) = 2 := by simp
  have := MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := E2)
  rw [h] at this
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ _

/-- A Lipschitz map of the plane takes null sets to null sets. -/
theorem lipschitz_image_null {K : ℝ≥0} {X : E2 → E2} (hX : LipschitzWith K X) {N : Set E2} (hN : volume N = 0) :
    volume (X '' N) = 0 := by
  refine volume_ac_hausdorff ?_
  have h := hX.hausdorffMeasure_image_le (d := 2) (by norm_num) N
  rw [hausdorff_ac_volume hN, mul_zero] at h
  exact le_antisymm h (zero_le)

theorem ae_comp_inv {X Y : E2 → E2} (h : IsDeformation X Y) {P : E2 → Prop} (hP : ∀ᵐ a, P a) : ∀ᵐ y, P (Y y) := by
  obtain ⟨K, hK⟩ := h.lipschitz
  rw [ae_iff] at hP ⊢
  refine measure_mono_null (fun y hy => ?_) (lipschitz_image_null hK hP)
  exact ⟨Y y, hy, h.right_inv y⟩

/-- The determinant of a linear map of the plane, tested with the second basis vector. -/
theorem det_mul_coord (L : E2 →L[ℝ] E2) (u : E2) :
    L.det * u 0 = (L u) 0 * (L ey) 1 - (L u) 1 * (L ey) 0 := by
  have hu : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hdet : L.det = (L (EuclideanSpace.single 0 1)) 0 * (L (EuclideanSpace.single 1 1)) 1 -
      (L (EuclideanSpace.single 1 1)) 0 * (L (EuclideanSpace.single 0 1)) 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have hLu : L u = u 0 • L (EuclideanSpace.single 0 (1 : ℝ)) + u 1 • L (EuclideanSpace.single 1 (1 : ℝ)) := by
    conv_lhs => rw [hu]
    simp
  rw [hdet, hLu, ey]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cross_le (p q : E2) : |p 0 * q 1 - p 1 * q 0| ≤ ‖q‖ * ‖p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (p 0 * q 0 + p 1 * q 1)]

theorem field_bound {B₀ : ℝ} {X Y B : E2 → E2} (h : IsDeformation X Y) (hB : CarriesField X (fun _ => B₀ • ey) B) :
    ∀ᵐ y, ∀ v : E2, |fderiv ℝ (lineLabel B₀ Y) y v| ≤ ‖B y‖ * ‖v‖ := by
  obtain ⟨K, hK⟩ := h.lipschitz
  obtain ⟨K', hK'⟩ := h.lipschitz_inv
  filter_upwards [ae_comp_inv h hB, ae_comp_inv h h.det_pos, ae_comp_inv h hK.ae_differentiableAt, hK'.ae_differentiableAt]
    with y hBy hJ hXd hYd v
  rw [h.right_inv y] at hBy
  set L := fderiv ℝ X (Y y) with hL
  set M := fderiv ℝ Y y with hM
  have hLM : ∀ v, L (M v) = v := by
    intro v
    have h1 : HasFDerivAt (X ∘ Y) (L.comp M) y := hXd.hasFDerivAt.comp y hYd.hasFDerivAt
    have h2 : X ∘ Y = id := funext h.right_inv
    rw [h2] at h1
    have h3 := h1.unique (hasFDerivAt_id y)
    exact DFunLike.congr_fun h3 v
  have hlab : fderiv ℝ (lineLabel B₀ Y) y v = B₀ * (M v) 0 := by
    have h1 : HasFDerivAt (lineLabel B₀ Y) (B₀ • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp M)) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.comp y hYd.hasFDerivAt).const_mul B₀
    rw [h1.fderiv]
    simp
  have hc := det_mul_coord L (M v)
  rw [hLM] at hc
  have hc2 := cross_le v (L ey)
  rw [← hc, abs_mul, abs_of_pos hJ] at hc2
  rw [hlab, hBy, map_smul, norm_smul, norm_smul, norm_inv, Real.norm_of_nonneg hJ.le, abs_mul, Real.norm_eq_abs]
  have h5 : |(M v) 0| ≤ L.det⁻¹ * (‖L ey‖ * ‖v‖) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hJ]; linarith
  calc |B₀| * |(M v) 0| ≤ |B₀| * (L.det⁻¹ * (‖L ey‖ * ‖v‖)) := by gcongr
    _ = _ := by ring

end FilA

end MagneticThreshold

end
