/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerTest
public import MagneticThreshold.Proofs.LayerMeans

/-! # The difference field of a layer has no divergence -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {G L B₀ S Z₀ : ℝ} {ρ : E3 → ℝ} {B : E3 → E3}

/-- A periodic function that is integrable on the cell is locally integrable. -/
theorem locallyIntegrable_of_cell (hL : 0 < L) {E : Type*} [NormedAddCommGroup E] {f : E3 → E} (hf : IsLayerPeriodic L f)
    (h : IntegrableOn f (layerCell L)) : LocallyIntegrable f := by
  let T : ℤ × ℤ → Set E3 := fun k => (fun x => x + layerShift L k) ⁻¹' layerCell L
  have hT : ∀ k, IntegrableOn f (T k) := by
    intro k
    have h1 : MeasurePreserving (fun x : E3 => x + layerShift L k) (volume.restrict (T k)) (volume.restrict (layerCell L)) :=
      (measurePreserving_add_right volume _).restrict_preimage_emb (measurableEmbedding_addRight _) _
    have h2 := (h1.integrable_comp_emb (measurableEmbedding_addRight _)).mpr h
    have e : f ∘ (fun x : E3 => x + layerShift L k) = f := funext fun x => hf.shift x k
    rwa [e] at h2
  refine locallyIntegrable_of_ball fun R => ?_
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
  have h3 : IntegrableOn f (⋃ k ∈ S, T (-k)) := by
    rw [integrableOn_finset_iUnion]
    exact fun k _ => hT (-k)
  exact h3.mono_set hsub

theorem HasWeakDiv.add {F F' : E3 → E3} {f f' : E3 → ℝ} (h : HasWeakDiv F f) (h' : HasWeakDiv F' f') :
    HasWeakDiv (fun x => F x + F' x) (fun x => f x + f' x) := by
  refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun φ hφ => ?_⟩
  have hc : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ φ) := hφ.2.fderiv ℝ
  have i1 : Integrable fun x => f x * φ x := h.2.1.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
  have i2 : Integrable fun x => f' x * φ x := h'.2.1.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
  simp only [map_add, add_mul]
  rw [integral_add (integrable_clm_apply_of_hasCompactSupport h.1 hc hs) (integrable_clm_apply_of_hasCompactSupport h'.1 hc hs), integral_add i1 i2,
    h.2.2 φ hφ, h'.2.2 φ hφ]
  ring

theorem HasWeakDiv.neg {F : E3 → E3} {f : E3 → ℝ} (h : HasWeakDiv F f) : HasWeakDiv (fun x => -F x) (fun x => -f x) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ => ?_⟩
  simp only [map_neg, neg_mul, integral_neg, h.2.2 φ hφ]

theorem hasDerivAt_overPoint (ξ : E2) (z : ℝ) : HasDerivAt (fun z => overPoint ξ z) ez z := by
  have e : (fun z => overPoint ξ z) = fun z => overPoint ξ 0 + z • ez := by
    funext z; ext i; fin_cases i <;> simp [overPoint, ez]
  rw [e]
  simpa using ((hasDerivAt_id z).smul_const ez).const_add (overPoint ξ 0)

theorem norm_le_overPoint (ξ : E2) (z : ℝ) : |z| ≤ ‖overPoint ξ z‖ := by simpa using abs_apply_le (overPoint ξ z) 2

/-- The integral over the space as an integral over the vertical lines. -/
theorem integral_lines {g : E3 → ℝ} (hg : Integrable g) : ∫ x, g x = ∫ ξ : E2, ∫ z : ℝ, g (overPoint ξ z) := by
  have h1 : Integrable (fun q : E2 × ℝ => g (overPoint q.1 q.2)) (volume.prod volume) := by
    have := (overEquiv_measurePreserving.integrable_comp_emb overEquiv.measurableEmbedding).mpr hg
    simpa only [Function.comp_def, overEquiv_apply] using this
  rw [← overEquiv_measurePreserving.integral_comp overEquiv.measurableEmbedding]
  simp only [overEquiv_apply]
  exact integral_prod _ h1

theorem layerMean_locallyIntegrable (hL : 0 < L) (h : IsLayer L B₀ S Z₀ ρ B) : LocallyIntegrable fun x : E3 => planeMean L ρ (x 2) :=
  locallyIntegrable_of_cell hL (isLayerPeriodic_height L _) (integrableOn_height (planeMean_integrable h.integrable))

/-- The divergence of the mean field of the gas. -/
theorem layerK_div (hG : 0 < G) (hL : 0 < L) (h : IsLayer L B₀ S Z₀ ρ B) :
    HasWeakDiv (fun x => layerK G L ρ (x 2) • ez) (fun x => 4 * Real.pi * G * planeMean L ρ (x 2)) := by
  obtain ⟨k1, k2, -, -⟩ := layerK_facts hG hL h
  have hm : Measurable fun x : E3 => layerK G L ρ (x 2) := k1.comp (by fun_prop)
  have hl : LocallyIntegrable fun x : E3 => layerK G L ρ (x 2) • ez := by
    refine (locSq_of_bound (C := 2 * Real.pi * G * S) (hm.aestronglyMeasurable.smul_const ez) (ae_of_all _ fun x => ?_)).locallyIntegrable
    rw [norm_smul, norm_ez, mul_one]; exact k2 _
  have hr : LocallyIntegrable fun x : E3 => 4 * Real.pi * G * planeMean L ρ (x 2) := by
    intro x
    obtain ⟨s, hs, hi⟩ := layerMean_locallyIntegrable hL h x
    exact ⟨s, hs, hi.const_mul _⟩
  refine ⟨hl, hr, fun φ hφ => ?_⟩
  have i1 := integrable_clm_apply_of_hasCompactSupport hl (hφ.1.continuous_fderiv (by simp)) (hφ.2.fderiv ℝ)
  have i2 : Integrable fun x : E3 => 4 * Real.pi * G * planeMean L ρ (x 2) * φ x := hr.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
  rw [integral_lines i1, integral_lines i2, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  obtain ⟨R, -, hR⟩ := hφ.2.exists_norm_le
  have e : (fun z => overPoint ξ z) = fun z => overPoint ξ 0 + z • ez := by
    funext z; ext i; fin_cases i <;> simp [overPoint, ez]
  have hd : ContDiff ℝ 1 fun z => φ (overPoint ξ z) := by
    have : ContDiff ℝ 1 fun z : ℝ => overPoint ξ z := by rw [e]; fun_prop
    exact (hφ.1.of_le (by simp)).comp this
  have hc : HasCompactSupport fun z => φ (overPoint ξ z) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    exact (norm_le_overPoint ξ z).trans (hR _ hz)
  have h1 := layerK_deriv (G := G) h hd hc
  have h2 : ∀ z, deriv (fun z => φ (overPoint ξ z)) z = fderiv ℝ φ (overPoint ξ z) ez := fun z =>
    ((hφ.1.differentiable (by simp) (overPoint ξ z)).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_overPoint ξ z)).deriv
  simp only [h2] at h1
  simp only [overPoint_two, map_smul, smul_eq_mul]
  rw [show (∫ z, layerK G L ρ z * fderiv ℝ φ (overPoint ξ z) ez) = ∫ z, fderiv ℝ φ (overPoint ξ z) ez * layerK G L ρ z from
    integral_congr_ae (ae_of_all _ fun z => mul_comm _ _), h1]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

/-- The difference field `-h B - g`. -/
def layerDiff (G L : ℝ) (ρ : E3 → ℝ) (B : E3 → E3) (h : E3 → ℝ) (V : E3 → E3) (x : E3) : E3 :=
  -(h x • B x) + (-V x + layerK G L ρ (x 2) • ez)

theorem layerDiff_div (hG : 0 < G) (hL : 0 < L) (hl : IsLayer L B₀ S Z₀ ρ B) {h : E3 → ℝ} (hh : IsLoading G ρ B h) {u : E3 → ℝ} {V : E3 → E3}
    (hu : IsLayerPotential G L ρ u V) : HasWeakDiv (layerDiff G L ρ B h V) 0 := by
  have h1 := hh.div_eq.neg.add (hu.div_eq.neg.add (layerK_div hG hL hl))
  have e : (fun x : E3 => -(4 * Real.pi * G * ρ x) + (-(-(4 * Real.pi * G) * (ρ x - planeMean L ρ (x 2))) + 4 * Real.pi * G * planeMean L ρ (x 2))) = 0 := by
    funext x; simp only [Pi.zero_apply]; ring
  rw [e] at h1
  exact h1

theorem layerDiff_periodic (hl : IsLayer L B₀ S Z₀ ρ B) {h : E3 → ℝ} (hper : IsLayerPeriodic L h) {V : E3 → E3} (hV : IsLayerPeriodic L V) :
    IsLayerPeriodic L (layerDiff G L ρ B h V) := by
  intro x
  have h1 : layerK G L ρ ((x + EuclideanSpace.single 0 L : E3) 2) = layerK G L ρ (x 2) := (isLayerPeriodic_height L (layerK G L ρ) x).1
  have h2 : layerK G L ρ ((x + EuclideanSpace.single 1 L : E3) 2) = layerK G L ρ (x 2) := (isLayerPeriodic_height L (layerK G L ρ) x).2
  exact ⟨by unfold layerDiff; rw [(hper x).1, (hl.field_periodic x).1, (hV x).1, h1],
    by unfold layerDiff; rw [(hper x).2, (hl.field_periodic x).2, (hV x).2, h2]⟩

end MagneticThreshold

end
