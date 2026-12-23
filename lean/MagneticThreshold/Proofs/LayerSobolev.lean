/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerCell

/-! # The inequality of Sobolev on the cell -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem lintegral_lattice (hL : 0 < L) (g : E3 → ℝ≥0∞) : ∫⁻ x, g x = ∑' k : ℤ × ℤ, ∫⁻ x in layerCell L, g (x + layerShift L k) := by
  let T : ℤ × ℤ → Set E3 := fun k => (fun x => x + layerShift L (-k)) ⁻¹' layerCell L
  have hmp : ∀ k, MeasurePreserving (fun x : E3 => x + layerShift L k) volume volume := fun k => measurePreserving_add_right volume _
  have hT : ∀ k, MeasurableSet (T k) := fun k => (hmp (-k)).measurable (measurableSet_layerCell L)
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro k m hkm
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    exact hkm (neg_injective (((mem_shift_cell hL x _).mp h1).trans ((mem_shift_cell hL x _).mp h2).symm))
  have hU : ⋃ k, T k = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨k, hk⟩ := exists_shift_cell hL x
    exact mem_iUnion.mpr ⟨-k, by simpa [T] using hk⟩
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hT hd]
  refine tsum_congr fun k => ?_
  rw [← (hmp k).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)]
  congr 2
  ext x
  have : layerShift L k + layerShift L (-k) = 0 := by rw [← layerShift_add]; ext i; fin_cases i <;> simp
  simp only [T, mem_preimage, add_assoc, this, add_zero]

/-- A periodic function times a bounded function in the plane: the norm over the space is bounded by the norm over the cell. -/
theorem plane_mul_norm [NormedSpace ℝ E] (hL : 0 < L) {a : E3 → ℝ} (ha : PlaneBdd a) (hc : Continuous a) {M : ℝ≥0} (hM : ∀ x, ‖a x‖ₑ ≤ M) :
    ∃ K : ℝ≥0, ∀ p : E3 → E, IsLayerPeriodic L p → AEStronglyMeasurable p volume →
      eLpNorm (fun x => a x • p x) 2 volume ≤ K * eLpNorm p 2 (volume.restrict (layerCell L)) := by
  obtain ⟨S, hS⟩ := ha.finset hL L
  refine ⟨(((S.card : ℝ≥0) * M ^ (2 : ℝ)) ^ (1 / 2 : ℝ) : ℝ≥0), fun p hp hm => ?_⟩
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hms : AEStronglyMeasurable (fun x => a x • p x) volume := hc.aestronglyMeasurable.smul hm
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hms,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm.restrict, h2, lintegral_lattice hL, tsum_eq_sum (s := S)]
  · have h1 : ∀ k ∈ S, ∫⁻ x in layerCell L, ‖a (x + layerShift L k) • p (x + layerShift L k)‖ₑ ^ (2 : ℝ) ≤
        (M : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x in layerCell L, ‖p x‖ₑ ^ (2 : ℝ) := by
      intro k _
      rw [← lintegral_const_mul'' _ (hm.restrict.enorm.pow_const _)]
      refine lintegral_mono fun x => ?_
      rw [hp.shift, enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      gcongr
      exact hM _
    calc (∑ k ∈ S, ∫⁻ x in layerCell L, ‖a (x + layerShift L k) • p (x + layerShift L k)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (∑ _k ∈ S, (M : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x in layerCell L, ‖p x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          gcongr with k hk
          exact h1 k hk
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          congr 1
          rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_natCast]
  · intro k hk
    rw [setLIntegral_congr_fun (g := fun _ => 0) (measurableSet_layerCell L)]
    · simp
    · intro x hx
      have h0 := hS x (by rw [abs_of_nonneg hx.1.1]; exact hx.1.2.le) (by rw [abs_of_nonneg hx.2.1]; exact hx.2.2.le) k hk
      simp only [h0, zero_smul, enorm_zero]
      exact ENNReal.zero_rpow_of_pos (by norm_num)

theorem norm_gradient (φ : E3 → ℝ) (x : E3) : ‖gradient φ x‖ = ‖fderiv ℝ φ x‖ := by rw [gradient, LinearIsometryEquiv.norm_map]

theorem cell_eLpNorm_gradient {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (μ : Measure E3) : eLpNorm (gradient φ) 2 μ = eLpNorm (fderiv ℝ φ) 2 μ :=
  eLpNorm_congr_norm_ae (gradient_continuous hφ).aestronglyMeasurable (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable
    (ae_of_all _ fun x => norm_gradient φ x)

theorem planeBump_deriv_bound {β : E3 → ℝ} (h1 : ContDiff ℝ 1 β) (h2 : PlaneBdd β) {b : ℝ → ℝ} (hbe : ∀ x, β x = b (x 0) * b (x 1)) :
    ∃ M : ℝ≥0, ∀ x, ‖fderiv ℝ β x‖ ≤ M := by
  have c1 : Continuous (fderiv ℝ β) := h1.continuous_fderiv one_ne_zero
  obtain ⟨R, hR⟩ := h2.fderiv
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) (R + R)).exists_bound_of_continuousOn c1.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun x => ?_⟩
  by_cases h0 : fderiv ℝ β x = 0
  · rw [h0, norm_zero]; exact NNReal.coe_nonneg _
  · let y : E3 := !₂[x 0, x 1, 0]
    have hxy : (fun x' => β (x' + (y - x))) = β := by
      funext x'
      have e0 : (x' + (y - x)) 0 = x' 0 := by simp [y]
      have e1 : (x' + (y - x)) 1 = x' 1 := by simp [y]
      rw [hbe, hbe, e0, e1]
    have h5 : fderiv ℝ β y = fderiv ℝ β x := by
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := β) (x := x) (y - x)
      rw [hxy, add_sub_cancel] at this
      exact this.symm
    rw [← h5]
    refine (hC y ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_add y).trans ?_
    have h6 := hR x h0
    have e0 : y 0 = x 0 := by simp [y]
    have e1 : y 1 = x 1 := by simp [y]
    have e2 : y 2 = 0 := by simp [y]
    rw [e0, e1, e2, abs_zero, add_zero]
    exact add_le_add h6.1 h6.2

theorem sobolev_algebra (C₀ K₁ K₂ : ℝ≥0) (a c : ℝ≥0∞) : (C₀ : ℝ≥0∞) * (K₁ * a + K₂ * c) ≤ ((C₀ * (K₁ + K₂) : ℝ≥0) : ℝ≥0∞) * (a + c) := by
  calc (C₀ : ℝ≥0∞) * (K₁ * a + K₂ * c) ≤ C₀ * ((K₁ + K₂) * a + (K₁ + K₂) * c) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by push_cast; ring

theorem gradient_mul {β φ : E3 → ℝ} (h1 : ContDiff ℝ 1 β) (hφ : ContDiff ℝ 1 φ) (x : E3) :
    gradient (fun x => β x * φ x) x = β x • gradient φ x + φ x • gradient β x := by
  have e : fderiv ℝ (fun x => β x * φ x) x = β x • fderiv ℝ φ x + φ x • fderiv ℝ β x :=
    fderiv_fun_mul (h1.differentiable one_ne_zero x) (hφ.differentiable one_ne_zero x)
  unfold gradient
  rw [e, map_add, map_smul, map_smul]

theorem cut_norm_one (hL : 0 < L) {β : E3 → ℝ} (h1 : ContDiff ℝ 1 β) (h2 : PlaneBdd β) (h3 : ∀ x, 0 ≤ β x ∧ β x ≤ 1) :
    ∃ K₁ : ℝ≥0, ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → IsLayerPeriodic L φ →
      eLpNorm (fun x => β x • gradient φ x) 2 volume ≤ K₁ * eLpNorm (gradient φ) 2 (volume.restrict (layerCell L)) := by
  obtain ⟨K₁, hK₁⟩ := plane_mul_norm (E := E3) hL h2 h1.continuous (M := 1) fun x => by
    rw [Real.enorm_eq_ofReal (h3 x).1]; simpa using (h3 x).2
  exact ⟨K₁, fun φ hφ hp => hK₁ (gradient φ) (hp.fderiv.comp fun l => (InnerProductSpace.toDual ℝ E3).symm l) (gradient_continuous hφ).aestronglyMeasurable⟩

theorem cut_norm_two (hL : 0 < L) {β : E3 → ℝ} (h1 : ContDiff ℝ 1 β) (h2 : PlaneBdd β) {M : ℝ≥0} (hM : ∀ x, ‖fderiv ℝ β x‖ ≤ M) :
    ∃ K₂ : ℝ≥0, ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → IsLayerPeriodic L φ →
      eLpNorm (fun x => φ x • gradient β x) 2 volume ≤ K₂ * eLpNorm φ 2 (volume.restrict (layerCell L)) := by
  have c1 : Continuous (gradient β) := gradient_continuous h1
  have hnb : PlaneBdd fun x => ‖gradient β x‖ := by
    obtain ⟨R, hR⟩ := h2.fderiv
    exact ⟨R, fun x hx => hR x fun h0 => hx ((norm_gradient β x).trans (by rw [h0, norm_zero]))⟩
  obtain ⟨K₂, hK₂⟩ := plane_mul_norm (E := ℝ) hL hnb c1.norm (M := M) fun x => by
    rw [enorm_norm, enorm_le_coe]; exact (norm_gradient β x).trans_le (hM x)
  refine ⟨K₂, fun φ hφ hp => ?_⟩
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae ?_ ?_ (ae_of_all _ fun x => ?_))) (hK₂ φ hp hφ.continuous.aestronglyMeasurable)
  · exact (hφ.continuous.smul c1).aestronglyMeasurable
  · exact (c1.norm.smul hφ.continuous).aestronglyMeasurable
  · rw [norm_smul, norm_smul, norm_norm, mul_comm]

/-- The norm of the derivative of a periodic function that is cut off in the plane. -/
theorem cut_deriv_norm (hL : 0 < L) {β : E3 → ℝ} (h1 : ContDiff ℝ 1 β) (h2 : PlaneBdd β) (h3 : ∀ x, 0 ≤ β x ∧ β x ≤ 1) {M : ℝ≥0}
    (hM : ∀ x, ‖fderiv ℝ β x‖ ≤ M) : ∃ K₁ K₂ : ℝ≥0, ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → IsLayerPeriodic L φ →
      eLpNorm (fderiv ℝ fun x => β x * φ x) 2 volume ≤
        K₁ * eLpNorm (gradient φ) 2 (volume.restrict (layerCell L)) + K₂ * eLpNorm φ 2 (volume.restrict (layerCell L)) := by
  obtain ⟨K₁, hK₁⟩ := cut_norm_one hL h1 h2 h3
  obtain ⟨K₂, hK₂⟩ := cut_norm_two hL h1 h2 hM
  refine ⟨K₁, K₂, fun φ hφ hp => ?_⟩
  have e : gradient (fun x => β x * φ x) = (fun x => β x • gradient φ x) + fun x => φ x • gradient β x := funext fun x => gradient_mul h1 hφ x
  rw [← cell_eLpNorm_gradient (h1.mul hφ), e]
  exact le_trans (eLpNorm_add_le (by norm_num)) (add_le_add (hK₁ φ hφ hp) (hK₂ φ hφ hp))

/-- The inequality of Sobolev on the cell. -/
theorem cell_sobolev (hL : 0 < L) : ∃ K : ℝ≥0, ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → IsLayerPeriodic L φ → HeightBdd φ →
    eLpNorm φ 6 (volume.restrict (layerCell L)) ≤
      K * (eLpNorm (gradient φ) 2 (volume.restrict (layerCell L)) + eLpNorm φ 2 (volume.restrict (layerCell L))) := by
  obtain ⟨β, h1', h2, h3, h4, b, hb, hbc, hbe⟩ := exists_planeBump hL
  have h1 : ContDiff ℝ 1 β := h1'.of_le (by simp)
  obtain ⟨M, hM⟩ := planeBump_deriv_bound h1 h2 hbe
  obtain ⟨K₁, K₂, hK⟩ := cut_deriv_norm hL h1 h2 h3 hM
  let C₀ : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure E3) 2
  refine ⟨C₀ * (K₁ + K₂), fun φ hφ hp hz => ?_⟩
  have hψ : ContDiff ℝ 1 (fun x => β x * φ x) := h1.mul hφ
  have hψc : HasCompactSupport (fun x => β x * φ x) := by
    obtain ⟨R, hR⟩ := h2
    obtain ⟨R', hR'⟩ := hz
    exact hasCompactSupport_of_bdd ⟨R, fun x hx => hR x (left_ne_zero_of_mul hx)⟩ ⟨R', fun x hx => hR' x (right_ne_zero_of_mul hx)⟩
  have h5 : eLpNorm φ 6 (volume.restrict (layerCell L)) ≤ eLpNorm (fun x => β x * φ x) 6 volume := by
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact (ae_restrict_iff' (measurableSet_layerCell L)).mpr (ae_of_all _ fun x hx => by simp only [h4 x hx, one_mul])
  have h6 : eLpNorm (fun x => β x * φ x) 6 volume ≤ C₀ * eLpNorm (fderiv ℝ fun x => β x * φ x) 2 volume := by
    have := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure E3) hψ hψc (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
    exact_mod_cast this
  exact (h5.trans h6).trans ((mul_le_mul_right (hK φ hφ hp) _).trans (sobolev_algebra _ _ _ _ _))

end MagneticThreshold

end
