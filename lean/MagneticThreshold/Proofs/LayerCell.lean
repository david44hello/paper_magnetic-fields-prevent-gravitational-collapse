/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerDiv
public import MagneticThreshold.Proofs.LayerPoincare

/-! # Differentiable periodic functions on the cell -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- `f` vanishes for large `|z|`. -/
def HeightBdd [Zero E] (f : E3 → E) : Prop := ∃ R : ℝ, ∀ x, f x ≠ 0 → |x 2| ≤ R

theorem norm_le_abs_add (x : E3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)), mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

theorem hasCompactSupport_of_bdd {f : E3 → E} (h : PlaneBdd f) (h' : HeightBdd f) : HasCompactSupport f := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (R + R + R')) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact (norm_le_abs_add x).trans (add_le_add (add_le_add (hR x hx).1 (hR x hx).2) (hR' x hx))

theorem HeightBdd.fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E} (hf : HeightBdd f) : HeightBdd (fderiv ℝ f) := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨R, fun x hx => ?_⟩
  have h1 : x ∈ tsupport f := support_fderiv_subset ℝ hx
  have h2 : IsClosed {y : E3 | |y 2| ≤ R} := isClosed_le (by fun_prop : Continuous fun y : E3 => |y 2|) continuous_const
  exact h2.closure_subset_iff.mpr (fun y hy => hR y hy) h1

/-- A continuous function that vanishes for large `|z|` is in every `L^p` of the cell. -/
theorem memLp_cell {f : E3 → E} (hf : Continuous f) (h : HeightBdd f) (p : ENNReal) : MemLp f p (volume.restrict (layerCell L)) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) (L + L + |R|)).exists_bound_of_continuousOn hf.continuousOn
  have hfin : volume (layerCell L ∩ {x : E3 | |x 2| ≤ R}) < ⊤ := (measure_mono (cell_slab_subset R)).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure ((volume : Measure E3).restrict (layerCell L ∩ {x : E3 | |x 2| ≤ R})) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have h1 : MemLp f p (volume.restrict (layerCell L ∩ {x : E3 | |x 2| ≤ R})) := by
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' ((measurableSet_layerCell L).inter (measurableSet_slab R))).mpr (ae_of_all _ fun x hx => hC x (cell_slab_subset R hx))
  have h2 : MemLp ({x : E3 | |x 2| ≤ R}.indicator f) p (volume.restrict (layerCell L)) := by
    rw [memLp_indicator_iff_restrict (measurableSet_slab R).nullMeasurableSet, Measure.restrict_restrict (measurableSet_slab R), inter_comm]
    exact h1
  have e : {x : E3 | |x 2| ≤ R}.indicator f = f := indicator_eq_self.mpr fun x hx => hR x hx
  rwa [e] at h2

theorem integrableOn_cell_of_continuous {f : E3 → E} (hf : Continuous f) (h : HeightBdd f) : IntegrableOn f (layerCell L) :=
  memLp_one_iff_integrable.mp (memLp_cell hf h 1)

theorem overPoint_continuous (z : ℝ) : Continuous fun ξ : E2 => overPoint ξ z := by unfold overPoint; fun_prop

theorem plane_bound {f : E3 → E} (hf : Continuous f) (R : ℝ) : ∃ C, ∀ ξ ∈ planeCell L, ∀ z : ℝ, |z| ≤ R → ‖f (overPoint ξ z)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) (L + L + R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun ξ hξ z hz => hC _ ?_⟩
  rw [mem_closedBall_zero_iff]
  refine (norm_le_abs_add _).trans ?_
  simp only [overPoint_zero, overPoint_one, overPoint_two]
  exact add_le_add (add_le_add (by rw [abs_of_nonneg hξ.1.1]; exact hξ.1.2.le) (by rw [abs_of_nonneg hξ.2.1]; exact hξ.2.2.le)) hz

theorem plane_integrable {f : E3 → E} (hf : Continuous f) (z : ℝ) : IntegrableOn (fun ξ => f (overPoint ξ z)) (planeCell L) := by
  obtain ⟨C, hC⟩ := plane_bound (L := L) hf |z|
  refine Integrable.of_bound (hf.comp (overPoint_continuous z)).aestronglyMeasurable C ?_
  exact (ae_restrict_iff' (measurableSet_planeCell L)).mpr (ae_of_all _ fun ξ hξ => hC ξ hξ z le_rfl)

theorem planeMean_continuous {f : E3 → ℝ} (hf : Continuous f) : Continuous (planeMean L f) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨C, hC⟩ := plane_bound (L := L) hf (|z₀| + 1)
  refine ContinuousAt.mul continuousAt_const ?_
  refine continuousAt_of_dominated (bound := fun _ => C) (Eventually.of_forall fun z => (hf.comp (overPoint_continuous z)).aestronglyMeasurable) ?_
    (integrable_const C) ?_
  · filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
    refine (ae_restrict_iff' (measurableSet_planeCell L)).mpr (ae_of_all _ fun ξ hξ => hC ξ hξ z ?_)
    rw [mem_ball, Real.dist_eq] at hz
    linarith [abs_sub_abs_le_abs_sub z z₀]
  · exact ae_of_all _ fun ξ => (hf.continuousAt.comp (hasDerivAt_overPoint ξ z₀).continuousAt)

theorem planeMean_hasDerivAt {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (z₀ : ℝ) :
    HasDerivAt (planeMean L f) (planeMean L (fun x => fderiv ℝ f x ez) z₀) z₀ := by
  have hc : Continuous fun x => fderiv ℝ f x ez := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := plane_bound (L := L) hc (|z₀| + 1)
  refine HasDerivAt.const_mul _ ?_
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) (F := fun z ξ => f (overPoint ξ z))
    (F' := fun z ξ => fderiv ℝ f (overPoint ξ z) ez) (ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hf.continuous.comp (overPoint_continuous z)).aestronglyMeasurable) (plane_integrable hf.continuous z₀)
    (hc.comp (overPoint_continuous z₀)).aestronglyMeasurable ?_ (integrable_const C) ?_).2
  · refine (ae_restrict_iff' (measurableSet_planeCell L)).mpr (ae_of_all _ fun ξ hξ z hz => hC ξ hξ z ?_)
    rw [mem_ball, Real.dist_eq] at hz
    linarith [abs_sub_abs_le_abs_sub z z₀]
  · exact ae_of_all _ fun ξ z _ => (hf.differentiable one_ne_zero (overPoint ξ z)).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_overPoint ξ z)

theorem planeMean_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (planeMean L f) := by
  have e : deriv (planeMean L f) = planeMean L (fun x => fderiv ℝ f x ez) := funext fun z => (planeMean_hasDerivAt hf z).deriv
  rw [contDiff_one_iff_deriv, e]
  exact ⟨fun z => (planeMean_hasDerivAt hf z).differentiableAt, planeMean_continuous ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)⟩

theorem gradient_apply (φ : E3 → ℝ) (x : E3) (i : Fin 3) : gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have h : ⟪gradient φ x, EuclideanSpace.single i 1⟫ = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, EuclideanSpace.inner_single_right]; simp

/-- The plane cell is a square. -/
theorem planeCell_square (L : ℝ) (F : E2 → ℝ) : ∫ ξ in planeCell L, F ξ = ∫ p in Ico 0 L ×ˢ Ico 0 L, F !₂[p.1, p.2] := by
  let e : E2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have h1 := he.setIntegral_preimage_emb e.measurableEmbedding (fun p => F !₂[p.1, p.2]) (Ico 0 L ×ˢ Ico 0 L)
  rw [← h1]
  have e1 : ∀ ξ : E2, e ξ = (ξ 0, ξ 1) := fun ξ => rfl
  have e2 : e ⁻¹' (Ico 0 L ×ˢ Ico 0 L) = planeCell L := by
    ext ξ; simp only [mem_preimage, e1, mem_prod, planeCell, Set.mem_ofPred_eq]
  rw [e2]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [e1]
  congr 1
  ext i; fin_cases i <;> simp

/-- The inequality of Poincaré on one plane. -/
theorem plane_poincare (hL : 0 < L) {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) {z : ℝ} (h₀ : planeMean L φ z = 0) :
    planeMean L (fun x => φ x ^ 2) z ≤ 2 * L ^ 2 * planeMean L (fun x => ‖gradient φ x‖ ^ 2) z := by
  have hp : (0 : ℝ) < (L ^ 2)⁻¹ := by positivity
  let e₀ : E3 := EuclideanSpace.single 0 1
  let e₁ : E3 := EuclideanSpace.single 1 1
  let A : ℝ × ℝ → E3 := fun p => p.1 • e₀ + p.2 • e₁ + z • ez
  have hA : ∀ p : ℝ × ℝ, overPoint !₂[p.1, p.2] z = A p := by
    intro p; ext i; fin_cases i <;> simp [overPoint, A, e₀, e₁, ez]
  have hAd : ∀ p, HasFDerivAt A ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₁) p := fun p =>
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const e₀).add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const e₁)).add_const _
  have hAc : ContDiff ℝ 1 A := by simp only [A]; fun_prop
  have hg : ContDiff ℝ 1 (fun p => φ (A p)) := hφ.comp hAc
  have hD : ∀ p v, fderiv ℝ (fun p => φ (A p)) p v = fderiv ℝ φ (A p) (v.1 • e₀ + v.2 • e₁) := by
    intro p v
    have h1 : fderiv ℝ (fun p => φ (A p)) p = (fderiv ℝ φ (A p)).comp _ := ((hφ.differentiable one_ne_zero (A p)).hasFDerivAt.comp p (hAd p)).fderiv
    rw [h1]; simp
  have h1 : ∫ p in Ico 0 L ×ˢ Ico 0 L, φ (A p) = 0 := by
    have h2 : ∫ ξ in planeCell L, φ (overPoint ξ z) = 0 := (mul_eq_zero.mp h₀).resolve_left hp.ne'
    rw [planeCell_square L fun ξ => φ (overPoint ξ z)] at h2
    simpa only [hA] using h2
  have h3 := square_poincare hL hg h1
  have cg : Continuous (gradient φ) := (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have h4 : ∫ p in Ico 0 L ×ˢ Ico 0 L, (fderiv ℝ (fun p => φ (A p)) p (1, 0) ^ 2 + fderiv ℝ (fun p => φ (A p)) p (0, 1) ^ 2) ≤
      ∫ p in Ico 0 L ×ˢ Ico 0 L, ‖gradient φ (A p)‖ ^ 2 := by
    have cD := hg.continuous_fderiv one_ne_zero
    rw [square_measure]
    refine integral_mono_ae (square_integrable L (((cD.clm_apply continuous_const).pow 2).add ((cD.clm_apply continuous_const).pow 2)))
      (square_integrable L ((cg.comp hAc.continuous).norm.pow 2)) (ae_of_all _ fun p => ?_)
    simp only [hD, one_smul, zero_smul, add_zero, zero_add]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, gradient_apply, gradient_apply]
    nlinarith [sq_nonneg (gradient φ (A p) 2)]
  unfold planeMean
  rw [planeCell_square L fun ξ => φ (overPoint ξ z) ^ 2, planeCell_square L fun ξ => ‖gradient φ (overPoint ξ z)‖ ^ 2]
  simp only [hA]
  calc (L ^ 2)⁻¹ * ∫ p in Ico 0 L ×ˢ Ico 0 L, φ (A p) ^ 2 ≤ (L ^ 2)⁻¹ * (2 * L ^ 2 * ∫ p in Ico 0 L ×ˢ Ico 0 L, ‖gradient φ (A p)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) hp.le
    _ = _ := by ring

theorem HeightBdd.gradient {φ : E3 → ℝ} (hz : HeightBdd φ) : HeightBdd (gradient φ) := by
  obtain ⟨R, hR⟩ := hz.fderiv
  exact ⟨R, fun x hx => hR x fun h0 => hx (by rw [_root_.gradient, h0, map_zero])⟩

theorem gradient_continuous {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

/-- The inequality of Poincaré on the cell. -/
theorem cell_poincare (hL : 0 < L) {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hz : HeightBdd φ) (h₀ : ∀ z, planeMean L φ z = 0) :
    ∫ x in layerCell L, φ x ^ 2 ≤ 2 * L ^ 2 * ∫ x in layerCell L, ‖gradient φ x‖ ^ 2 := by
  have i1 : IntegrableOn (fun x => φ x ^ 2) (layerCell L) := (memLp_cell hφ.continuous hz 2).integrable_sq
  have i2 : IntegrableOn (fun x => ‖gradient φ x‖ ^ 2) (layerCell L) :=
    (memLp_two_iff_integrable_sq_norm (gradient_continuous hφ).aestronglyMeasurable).mp (memLp_cell (gradient_continuous hφ) hz.gradient 2)
  rw [integral_planeMean hL i1, integral_planeMean hL i2]
  have h1 : ∫ z, planeMean L (fun x => φ x ^ 2) z ≤ ∫ z, 2 * L ^ 2 * planeMean L (fun x => ‖gradient φ x‖ ^ 2) z :=
    integral_mono (planeMean_integrable i1) ((planeMean_integrable i2).const_mul _) fun z => plane_poincare hL hφ (h₀ z)
  rw [integral_const_mul] at h1
  calc _ ≤ L ^ 2 * (2 * L ^ 2 * ∫ z, planeMean L (fun x => ‖gradient φ x‖ ^ 2) z) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end MagneticThreshold

end
