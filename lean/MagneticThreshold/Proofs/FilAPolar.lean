/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilADefs

/-! # Polar coordinates around a point -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem norm_pol {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pol r θ‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [pol, Real.norm_eq_abs, sq_abs]
  have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  simp [this, Real.sqrt_sq hr]

theorem lintegral_pol (x : E2) (f : E2 → ℝ≥0∞) :
    ∫⁻ y, f y = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 * f (x + pol p.1 p.2) := by
  rw [← lintegral_add_left_eq_self f x]
  have e1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have e2 := (volume_preserving_finTwoArrow ℝ).symm
  have e := e1.comp e2
  have hemb : MeasurableEmbedding ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) :=
    (MeasurableEquiv.measurableEmbedding _).comp (MeasurableEquiv.measurableEmbedding _)
  rw [← e.lintegral_comp_emb hemb, ← lintegral_comp_polarCoord_symm]
  refine lintegral_congr fun p => ?_
  rw [smul_eq_mul]
  congr 3

theorem lintegral_pol_iterated (x : E2) {f : E2 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * f (x + pol r θ) := by
  rw [lintegral_pol x f, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  refine Measurable.aemeasurable ?_
  have : Measurable fun p : ℝ × ℝ => x + pol p.1 p.2 := by
    refine Continuous.measurable ?_
    unfold pol; fun_prop
  exact (measurable_fst.ennreal_ofReal).mul (hf.comp this)

theorem ae_pol (x : E2) {P : E2 → Prop} (h : ∀ᵐ y, P y) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ θ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), P (x + pol r θ) := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hf : Measurable (N.indicator (1 : E2 → ℝ≥0∞)) := measurable_one.indicator hNm
  have h1 := lintegral_pol_iterated x hf
  rw [lintegral_indicator_one hNm, hN0] at h1
  have hmap : Measurable fun p : ℝ × ℝ => x + pol p.1 p.2 := by
    refine Continuous.measurable ?_
    unfold pol; fun_prop
  have hj : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * N.indicator (1 : E2 → ℝ≥0∞) (x + pol p.1 p.2) :=
    (measurable_fst.ennreal_ofReal).mul (hf.comp hmap)
  have h2 := (lintegral_eq_zero_iff (hj.lintegral_prod_right' (ν := volume.restrict (Ioo (-Real.pi) Real.pi)))).1 h1.symm
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioi] with r hr hr0
  have h3 := (lintegral_eq_zero_iff (hj.comp (measurable_const.prodMk measurable_id))).1 hr
  filter_upwards [h3] with θ hθ
  by_contra hP
  have hmem : x + pol r θ ∈ N := hN hP
  have hr0' : 0 < r := hr0
  simp only [Function.comp_apply, id_eq, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, Pi.zero_apply,
    ENNReal.ofReal_eq_zero] at hθ
  linarith

end FilA

end MagneticThreshold

end
