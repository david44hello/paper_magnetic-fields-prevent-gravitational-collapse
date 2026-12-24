/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerFub
public import MagneticThreshold.Proofs.LayerMollify

/-! # Testing on the cell with square integrable weak gradients -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ} {E : Type*} [NormedAddCommGroup E]

instance (R : ℝ) : IsFiniteMeasure ((volume : Measure E3).restrict (closedBall 0 R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩

theorem locallyIntegrable_of_ball {f : E3 → E} (h : ∀ R : ℝ, IntegrableOn f (closedBall 0 R)) : LocallyIntegrable f := by
  intro x
  refine ⟨closedBall 0 (‖x‖ + 1), mem_of_superset (ball_mem_nhds x one_pos) fun y hy => ?_, h _⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_ball, dist_eq_norm] at hy
  linarith [norm_sub_norm_le y x]

theorem LocSq.locallyIntegrable {f : E3 → E} (h : LocSq f) : LocallyIntegrable f :=
  locallyIntegrable_of_ball fun R => (h R).integrable (by norm_num)

theorem LocSq.add {f g : E3 → E} (hf : LocSq f) (hg : LocSq g) : LocSq (fun x => f x + g x) := fun R => (hf R).add (hg R)

theorem LocSq.sub {f g : E3 → E} (hf : LocSq f) (hg : LocSq g) : LocSq (fun x => f x - g x) := fun R => (hf R).sub (hg R)

theorem LocSq.neg {f : E3 → E} (hf : LocSq f) : LocSq (fun x => -f x) := fun R => (hf R).neg

theorem locSq_of_bound {f : E3 → E} (hm : AEStronglyMeasurable f volume) {C : ℝ} (h : ∀ᵐ x, ‖f x‖ ≤ C) : LocSq f := by
  intro R
  exact MemLp.of_bound hm.restrict C (ae_restrict_of_ae h)

/-- A periodic function that is square integrable on the cell is square integrable on bounded sets. -/
theorem locSq_of_cell (hL : 0 < L) {f : E3 → E} (hf : IsLayerPeriodic L f) (h : MemLp f 2 (volume.restrict (layerCell L))) : LocSq f := by
  let T : ℤ × ℤ → Set E3 := fun k => (fun x => x + layerShift L k) ⁻¹' layerCell L
  have hT : ∀ k, MemLp f 2 (volume.restrict (T k)) := by
    intro k
    have h1 : MeasurePreserving (fun x : E3 => x + layerShift L k) (volume.restrict (T k)) (volume.restrict (layerCell L)) :=
      (measurePreserving_add_right volume _).restrict_preimage_emb (measurableEmbedding_addRight _) _
    have h2 := h.comp_measurePreserving h1
    have e : f ∘ (fun x : E3 => x + layerShift L k) = f := funext fun x => hf.shift x k
    rwa [e] at h2
  have hU : ⋃ k, T k = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (exists_shift_cell hL x)
  have hm : AEStronglyMeasurable f volume := by
    have := aestronglyMeasurable_iUnion_iff.mpr fun k => (hT k).aestronglyMeasurable
    rwa [hU, Measure.restrict_univ] at this
  intro R
  rw [memLp_two_iff_integrable_sq_norm hm.restrict]
  let g : E3 → ℝ := fun x => (closedBall (0 : E3) R).indicator (fun _ => 1) x
  have hg : PlaneBdd g := PlaneBdd.of_bounded (R := R) fun x hx => by
    by_contra hne
    exact hx (indicator_of_notMem (by simpa using hne) _)
  obtain ⟨S, hS⟩ := hg.finset hL L
  have hsub : closedBall (0 : E3) R ⊆ ⋃ k ∈ S, T (-k) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_shift_cell hL x
    have e : x + layerShift L k + layerShift L (-k) = x := by
      rw [add_assoc, ← layerShift_add]; ext i; fin_cases i <;> simp
    refine mem_iUnion₂.mpr ⟨-k, ?_, by simpa [T] using hk⟩
    by_contra hne
    have h1 := hS (x + layerShift L k) (by rw [abs_of_nonneg hk.1.1]; exact hk.1.2.le) (by rw [abs_of_nonneg hk.2.1]; exact hk.2.2.le) _ hne
    rw [e] at h1
    have h2 : g x = 1 := indicator_of_mem hx _
    exact one_ne_zero (h2.symm.trans h1)
  have h3 : IntegrableOn (fun x => ‖f x‖ ^ 2) (⋃ k ∈ S, T (-k)) := by
    rw [integrableOn_finset_iUnion]
    exact fun k _ => (memLp_two_iff_integrable_sq_norm (hT (-k)).aestronglyMeasurable).mp (hT (-k))
  exact h3.mono_set hsub

theorem LocSq.memLp_smul [NormedSpace ℝ E] {f : E3 → E} (h : LocSq f) {ψ : E3 → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    MemLp (fun x => ψ x • f x) 2 volume := by
  obtain ⟨R, -, hR⟩ := hc.exists_norm_le
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ
  have h1 : MemLp (fun x => ψ x • f x) 2 (volume.restrict (closedBall 0 R)) :=
    MemLp.of_le_mul (c := C) (h R) (hψ.aestronglyMeasurable.smul (h R).aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  have h2 := (memLp_indicator_iff_restrict (measurableSet_closedBall (x := (0 : E3)) (ε := R)).nullMeasurableSet).mpr h1
  have e : (closedBall (0 : E3) R).indicator (fun x => ψ x • f x) = fun x => ψ x • f x := by
    apply indicator_eq_self.mpr
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact hR x fun h0 => hx (by simp only [h0, zero_smul])
  rwa [e] at h2

theorem hasCompactSupport_plane_mul {Θ : E3 → ℝ} (h : PlaneBdd Θ) {χ : ℝ → ℝ} (hc : HasCompactSupport χ) :
    HasCompactSupport (fun x : E3 => Θ x * χ (x 2)) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', -, hR'⟩ := hc.exists_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (|R| + |R| + |R'|)) fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  have h4 := hR x (left_ne_zero_of_mul hx)
  have h5 := hR' (x 2) (right_ne_zero_of_mul hx)
  calc ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        simp only [Real.norm_eq_abs]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
          mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)), mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]
    _ ≤ _ := add_le_add (add_le_add (h4.1.trans (le_abs_self _)) (h4.2.trans (le_abs_self _))) (h5.trans (le_abs_self _))

theorem fderiv_height {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (x v : E3) : fderiv ℝ (fun x : E3 => χ (x 2)) x v = deriv χ (x 2) * v 2 := by
  have h2 : HasFDerivAt (fun x : E3 => x 2) (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) x := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have h3 := (hχ (x 2)).hasDerivAt.comp_hasFDerivAt x h2
  have h4 : fderiv ℝ (fun x : E3 => χ (x 2)) x = deriv χ (x 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) := h3.fderiv
  rw [h4]; simp

theorem integrable_inner_of_memLp {μ : Measure E3} {V F : E3 → E3} (hV : MemLp V 2 μ) (hF : MemLp F 2 μ) : Integrable (fun x => ⟪V x, F x⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hV.toLp V) (hF.toLp F)).congr ?_
  filter_upwards [hV.coeFn_toLp, hF.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem LocSq.inner {V F : E3 → E3} (hV : LocSq V) (hF : LocSq F) : LocallyIntegrable (fun x => ⟪V x, F x⟫) :=
  locallyIntegrable_of_ball fun R => integrable_inner_of_memLp (hV R) (hF R)

theorem LocSq.smul {u : E3 → ℝ} {F : E3 → E3} (hu : LocSq u) (hF : LocSq F) : LocallyIntegrable (fun x => u x • F x) :=
  locallyIntegrable_of_ball fun R => memLp_one_iff_integrable.mp ((hu R).smul (hF R))

theorem gradient_facts {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) : Continuous (gradient ψ) ∧ HasCompactSupport (gradient ψ) := by
  constructor
  · exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hψ.continuous_fderiv (by simp))
  · exact (hψc.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E3).symm) (map_zero _)

theorem cut_gradient_memLp {u : E3 → ℝ} {V : E3 → E3} (hu₂ : LocSq u) (hV₂ : LocSq V) {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    MemLp (fun x => ψ x • V x + u x • gradient ψ x) 2 volume := by
  obtain ⟨hgc, hgs⟩ := gradient_facts hψ hψc
  have hW1 : MemLp (fun x => ψ x • V x) 2 volume := hV₂.memLp_smul hψ.continuous hψc
  have h1 : MemLp (fun x => ‖gradient ψ x‖ • u x) 2 volume := hu₂.memLp_smul hgc.norm hgs.norm
  have hW2 : MemLp (fun x => u x • gradient ψ x) 2 volume := by
    refine h1.of_le (hu₂.locallyIntegrable.aestronglyMeasurable.smul hgc.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, norm_smul, norm_norm, mul_comm]
  exact hW1.add hW2

theorem cut_gradient_support {u : E3 → ℝ} {V : E3 → E3} {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    HasCompactSupport (fun x => ψ x * u x) ∧ HasCompactSupport (fun x => ψ x • V x + u x • gradient ψ x) := by
  have hgs := (gradient_facts hψ hψc).2
  refine ⟨hψc.mono fun x hx => left_ne_zero_of_mul hx, ?_⟩
  refine (hψc.isCompact.union hgs.isCompact |> HasCompactSupport.of_support_subset_isCompact) fun x hx => ?_
  by_contra hne
  rw [mem_union, not_or] at hne
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport hne.1, image_eq_zero_of_notMem_tsupport hne.2, zero_smul, smul_zero, add_zero])

theorem cut_gradient_pairing {u : E3 → ℝ} {V F : E3 → E3} (hu₂ : LocSq u) (hV₂ : LocSq V) (hF₂ : LocSq F) (hg : HasWeakGrad u V) (hdiv : HasWeakDiv F 0)
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) : ∫ x, ⟪ψ x • V x + u x • gradient ψ x, F x⟫ = 0 := by
  have hm : MemLp (fun x => ψ x • u x) 2 volume := hu₂.memLp_smul hψ.continuous hψc
  have hw : LocallyIntegrable (fun x => ψ x * u x) := hm.locallyIntegrable (by norm_num)
  obtain ⟨hs1, hs4⟩ := cut_gradient_support (u := u) (V := V) hψ hψc
  have hG := HasWeakGrad.smul hu₂.locallyIntegrable hV₂.locallyIntegrable hg hψ
  have hM := cut_gradient_memLp hu₂ hV₂ hψ hψc
  have h := HasWeakGrad.pairing (w := fun x => ψ x * u x) (W := fun x => ψ x • V x + u x • gradient ψ x) (F := F) hw hG hM hs1 hs4 hdiv hF₂
  exact h

/-- A field without divergence can be tested with `ψ u`, where `u` has a square integrable weak gradient. -/
theorem gradient_test {u : E3 → ℝ} {V F : E3 → E3} (hu₂ : LocSq u) (hV₂ : LocSq V) (hF₂ : LocSq F) (hg : HasWeakGrad u V) (hdiv : HasWeakDiv F 0)
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => ψ x * ⟪V x, F x⟫) ∧ Integrable (fun x => fderiv ℝ ψ x (u x • F x)) ∧
      (∫ x, ψ x * ⟪V x, F x⟫) + ∫ x, fderiv ℝ ψ x (u x • F x) = 0 := by
  have hp := cut_gradient_pairing hu₂ hV₂ hF₂ hg hdiv hψ hψc
  have e : ∀ x, ⟪ψ x • V x + u x • gradient ψ x, F x⟫ = ψ x * ⟪V x, F x⟫ + fderiv ℝ ψ x (u x • F x) := by
    intro x
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply, map_smul, smul_eq_mul]
  have i1 : Integrable (fun x => ψ x * ⟪V x, F x⟫) := (hV₂.inner hF₂).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have i2 : Integrable (fun x => fderiv ℝ ψ x (u x • F x)) :=
    integrable_clm_apply_of_hasCompactSupport (hu₂.smul hF₂) (hψ.continuous_fderiv (by simp)) (hψc.fderiv ℝ)
  refine ⟨i1, i2, ?_⟩
  rw [← integral_add i1 i2, ← hp]
  exact integral_congr_ae (ae_of_all _ fun x => (e x).symm)

/-- A field without divergence can be tested on the cell with `χ u`, where `u` is a periodic function with a square integrable weak gradient. -/
theorem cell_gradient_test (hL : 0 < L) {u : E3 → ℝ} {V F : E3 → E3} (hu : IsLayerPeriodic L u) (hV : IsLayerPeriodic L V) (hF : IsLayerPeriodic L F)
    (hu₂ : LocSq u) (hV₂ : LocSq V) (hF₂ : LocSq F) (hg : HasWeakGrad u V) (hdiv : HasWeakDiv F 0) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∫ x in layerCell L, χ (x 2) * ⟪V x, F x⟫ = -∫ x in layerCell L, deriv χ (x 2) * (u x * F x 2) := by
  obtain ⟨Θ, h1, h2, h3⟩ := exists_planeUnity hL
  have hχ' : ContDiff ℝ ∞ (fun x : E3 => χ (x 2)) := hχ.comp (by fun_prop)
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : E3 → ℝ, ψ = fun x => Θ x * χ (x 2) := ⟨_, rfl⟩
  have hψ : ContDiff ℝ ∞ ψ := by rw [hψdef]; exact h1.mul hχ'
  have hψc : HasCompactSupport ψ := by rw [hψdef]; exact hasCompactSupport_plane_mul h2 hc
  have hψb : PlaneBdd ψ := hψc.planeBdd
  have hsum : layerSum L ψ = fun x : E3 => χ (x 2) := by
    funext x; rw [hψdef, layerSum_mul hL h2 (isLayerPeriodic_height L χ), h3, one_mul]
  obtain ⟨i1, i2, hp⟩ := gradient_test hu₂ hV₂ hF₂ hg hdiv hψ hψc
  have b1 : PlaneBdd (fun x => ψ x * ⟪V x, F x⟫) := by
    obtain ⟨R, hR⟩ := hψb
    exact ⟨R, fun x hx => hR x (left_ne_zero_of_mul hx)⟩
  have b2 : PlaneBdd (fun x => fderiv ℝ ψ x (u x • F x)) := by
    obtain ⟨R, hR⟩ := hψb.fderiv
    exact ⟨R, fun x hx => hR x fun h0 => hx (by simp only [h0, _root_.zero_apply])⟩
  rw [(integral_eq_layerSum hL i1 b1).2, (integral_eq_layerSum hL i2 b2).2] at hp
  have p1 : IsLayerPeriodic L (fun x => ⟪V x, F x⟫) := hV.comp₂ hF fun a b => ⟪a, b⟫
  have p2 : IsLayerPeriodic L (fun x => u x • F x) := hu.comp₂ hF fun a b => a • b
  have e1 : ∀ x, layerSum L (fun x => ψ x * ⟪V x, F x⟫) x = χ (x 2) * ⟪V x, F x⟫ := fun x => by
    rw [layerSum_mul hL hψb p1, hsum]
  have e2 : ∀ x, layerSum L (fun x => fderiv ℝ ψ x (u x • F x)) x = deriv χ (x 2) * (u x * F x 2) := fun x => by
    rw [layerSum_clm hL hψb.fderiv p2, ← fderiv_layerSum hL hψb (hψ.differentiable (by simp)), hsum,
      fderiv_height (hχ.differentiable (by simp)), PiLp.smul_apply, smul_eq_mul]
  simp_rw [e1, e2] at hp
  linarith

end MagneticThreshold

end
