/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.PolarLip

/-! # Polarization does not raise the Dirichlet integral -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma volume_plane {n : E3} (hn : ‖n‖ = 1) (c : ℝ) : volume {x : E3 | ⟪x, n⟫ = c} = 0 := by
  let s : AffineSubspace ℝ E3 := AffineSubspace.mk' (c • n) (LinearMap.ker (innerSL ℝ n).toLinearMap)
  have hs : {x : E3 | ⟪x, n⟫ = c} = s := by
    ext x
    have h1 : x ∈ (s : Set E3) ↔ ⟪n, x - c • n⟫ = 0 := by
      simp [s, AffineSubspace.mem_mk']
    rw [h1, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, real_inner_comm]
    change ⟪x, n⟫ = c ↔ _
    constructor <;> intro h <;> linarith
  rw [hs]
  refine Measure.addHaar_affineSubspace volume s fun htop => ?_
  have h1 : (c + 1) • n ∈ (s : Set E3) := by
    rw [htop]
    trivial
  rw [← hs] at h1
  have h2 : ⟪(c + 1) • n, n⟫ = c := h1
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h2
  linarith

private lemma compl_half_ae {n : E3} (hn : ‖n‖ = 1) (c : ℝ) : ({x : E3 | ⟪x, n⟫ < c}ᶜ : Set E3) =ᵐ[volume] {x : E3 | c < ⟪x, n⟫} := by
  have h2 : ∀ᵐ x : E3, ⟪x, n⟫ ≠ c := by
    rw [ae_iff]
    simpa using volume_plane hn c
  rw [Filter.eventuallyEq_set]
  filter_upwards [h2] with x hx
  change ¬ (⟪x, n⟫ < c) ↔ c < ⟪x, n⟫
  exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hx.symm, fun h => not_lt.2 h.le⟩

private lemma preimage_half {n : E3} (hn : ‖n‖ = 1) (c : ℝ) : planeRefl n c ⁻¹' {x : E3 | c < ⟪x, n⟫} = {x : E3 | ⟪x, n⟫ < c} := by
  ext x
  change c < ⟪planeRefl n c x, n⟫ ↔ ⟪x, n⟫ < c
  rw [inner_planeRefl hn]
  constructor <;> intro h <;> linarith

private lemma measurableSet_half (n : E3) (c : ℝ) : MeasurableSet {x : E3 | ⟪x, n⟫ < c} := measurableSet_lt (by fun_prop) measurable_const

/-- The integral over space as an integral over the half space on the side of the origin. -/
private lemma lintegral_fold {n : E3} (hn : ‖n‖ = 1) (c : ℝ) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ x in {x | ⟪x, n⟫ < c}, (F x + F (planeRefl n c x)) := by
  have hH' : MeasurableSet {x : E3 | c < ⟪x, n⟫} := measurableSet_lt measurable_const (by fun_prop)
  rw [← lintegral_add_compl F (measurableSet_half n c), setLIntegral_congr (compl_half_ae hn c),
    ← (planeRefl_measurePreserving (c := c) hn).setLIntegral_comp_preimage hH' hF, preimage_half hn c, lintegral_add_left hF]

/-- On the near side the polarization is the larger value, at the mirror image it is the smaller one. -/
private lemma polarize_near {n : E3} {c : ℝ} (f : E3 → ℝ) {x : E3} (hx : ⟪x, n⟫ < c) :
    polarize n c f x = max (f x) (f (planeRefl n c x)) := if_pos hx.le

private lemma polarize_far {n : E3} (hn : ‖n‖ = 1) {c : ℝ} (f : E3 → ℝ) {x : E3} (hx : ⟪x, n⟫ < c) :
    polarize n c f (planeRefl n c x) = min (f (planeRefl n c x)) (f x) := by
  have h : ¬ ⟪planeRefl n c x, n⟫ ≤ c := by
    rw [inner_planeRefl hn]
    linarith
  rw [polarize, if_neg h, planeRefl_planeRefl hn]

private lemma norm_fderiv_comp_planeRefl {n : E3} (hn : ‖n‖ = 1) (c : ℝ) (h : E3 → ℝ) (x : E3) :
    ‖fderiv ℝ (fun y => h (planeRefl n c y)) x‖ = ‖fderiv ℝ h (planeRefl n c x)‖ := by
  have h0 : planeReflEquiv n 0 hn 0 = 0 := by
    change planeRefl n 0 0 = 0
    simp [planeRefl]
  let L : E3 ≃ₗᵢ[ℝ] E3 := (planeReflEquiv n 0 hn).toRealLinearIsometryEquivOfMapZero h0
  have h1 : ∀ y, planeRefl n c y = L y + (2 * c) • n := by
    intro y
    change planeRefl n c y = planeRefl n 0 y + (2 * c) • n
    simp only [planeRefl]
    module
  have h2 : (fun y => h (planeRefl n c y)) = (fun z => h (z + (2 * c) • n)) ∘ L.toContinuousLinearEquiv := by
    funext y
    exact congrArg h (h1 y)
  rw [h2, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right, h1]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (fderiv ℝ h (L x + (2 * c) • n)) L

/-- The larger and the smaller one of two functions have together the squared derivatives of the two functions. -/
private lemma sq_fderiv_max_min {f g : E3 → ℝ} (hf : Continuous f) (hg : Continuous g) {x : E3} (df : DifferentiableAt ℝ f x)
    (dg : DifferentiableAt ℝ g x) (du : DifferentiableAt ℝ (fun y => max (f y) (g y)) x) :
    ‖fderiv ℝ (fun y => max (f y) (g y)) x‖ ^ 2 + ‖fderiv ℝ (fun y => min (f y) (g y)) x‖ ^ 2 =
      ‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 := by
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · have h1 : (fun y => max (f y) (g y)) =ᶠ[𝓝 x] g := by
      filter_upwards [(isOpen_lt hf hg).mem_nhds h] with y hy using max_eq_right (le_of_lt hy)
    have h2 : (fun y => min (f y) (g y)) =ᶠ[𝓝 x] f := by
      filter_upwards [(isOpen_lt hf hg).mem_nhds h] with y hy using min_eq_left (le_of_lt hy)
    rw [h1.fderiv_eq, h2.fderiv_eq, add_comm]
  · have h1 : fderiv ℝ (fun y => max (f y) (g y)) x = fderiv ℝ f x := by
      have hm : IsLocalMin (fun y => max (f y) (g y) - f y) x := by
        refine Eventually.of_forall fun y => ?_
        have h3 : max (f x) (g x) - f x = 0 := by rw [← h, max_self, sub_self]
        change max (f x) (g x) - f x ≤ max (f y) (g y) - f y
        rw [h3]
        exact sub_nonneg.2 (le_max_left _ _)
      have h4 := hm.fderiv_eq_zero
      rw [fderiv_fun_sub du df] at h4
      exact sub_eq_zero.1 h4
    have h2 : fderiv ℝ (fun y => max (f y) (g y)) x = fderiv ℝ g x := by
      have hm : IsLocalMin (fun y => max (f y) (g y) - g y) x := by
        refine Eventually.of_forall fun y => ?_
        have h3 : max (f x) (g x) - g x = 0 := by rw [h, max_self, sub_self]
        change max (f x) (g x) - g x ≤ max (f y) (g y) - g y
        rw [h3]
        exact sub_nonneg.2 (le_max_right _ _)
      have h4 := hm.fderiv_eq_zero
      rw [fderiv_fun_sub du dg] at h4
      exact sub_eq_zero.1 h4
    have h5 : (fun y => min (f y) (g y)) = fun y => (f y + g y) - max (f y) (g y) := by
      funext y
      rw [← min_add_max (f y) (g y), add_sub_cancel_right]
    have h6 : fderiv ℝ (fun y => min (f y) (g y)) x = fderiv ℝ f x := by
      rw [h5, fderiv_fun_sub (df.fun_add dg) du, fderiv_fun_add df dg, h2, add_sub_cancel_right]
    rw [h6, h2, add_comm, ← h1, h2]
  · have h1 : (fun y => max (f y) (g y)) =ᶠ[𝓝 x] f := by
      filter_upwards [(isOpen_lt hg hf).mem_nhds h] with y hy using max_eq_left (le_of_lt hy)
    have h2 : (fun y => min (f y) (g y)) =ᶠ[𝓝 x] g := by
      filter_upwards [(isOpen_lt hg hf).mem_nhds h] with y hy using min_eq_right (le_of_lt hy)
    rw [h1.fderiv_eq, h2.fderiv_eq]

theorem energy_polarize {n : E3} (hn : ‖n‖ = 1) (c : ℝ) {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {r : ℝ} (hs : ∀ x, r < ‖x‖ → f x = 0) :
    ∫ x, ‖fderiv ℝ (polarize n c f) x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  have hmeas : ∀ h : E3 → ℝ, Measurable fun x => ENNReal.ofReal (‖fderiv ℝ h x‖ ^ 2) := fun h =>
    ((measurable_fderiv ℝ h).norm.pow_const 2).ennreal_ofReal
  have hconv : ∀ h : E3 → ℝ, ∫ x, ‖fderiv ℝ h x‖ ^ 2 = (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ h x‖ ^ 2)).toReal := fun h =>
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) ((measurable_fderiv ℝ h).norm.pow_const 2).aestronglyMeasurable
  have hR : LipschitzWith K (fun x => f (planeRefl n c x)) := by
    have h := hf.comp (planeRefl_isometry (c := c) hn).lipschitz
    rwa [mul_one] at h
  have hu : LipschitzWith K (fun x => max (f x) (f (planeRefl n c x))) := by
    have h := hf.max hR
    rwa [max_self] at h
  refine le_of_eq ?_
  rw [hconv, hconv, lintegral_fold hn c (hmeas _), lintegral_fold hn c (hmeas f)]
  congr 1
  refine lintegral_congr_ae ((ae_restrict_iff' (measurableSet_half n c)).2 ?_)
  filter_upwards [hf.ae_differentiableAt (μ := volume), hR.ae_differentiableAt (μ := volume), hu.ae_differentiableAt (μ := volume)] with x d₁ d₂ d₃ hx
  have hx' : ⟪x, n⟫ < c := hx
  have hRx : c < ⟪planeRefl n c x, n⟫ := by
    rw [inner_planeRefl hn]
    linarith
  have h1 : polarize n c f =ᶠ[𝓝 x] fun y => max (f y) (f (planeRefl n c y)) := by
    have hO : IsOpen {y : E3 | ⟪y, n⟫ < c} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hO.mem_nhds hx] with y hy using if_pos (le_of_lt hy)
  have h2 : polarize n c f =ᶠ[𝓝 (planeRefl n c x)] fun y => min (f y) (f (planeRefl n c y)) := by
    have hO : IsOpen {y : E3 | c < ⟪y, n⟫} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hO.mem_nhds hRx] with y hy using if_neg (not_le.2 hy)
  have h3 : ‖fderiv ℝ (fun y => min (f y) (f (planeRefl n c y))) (planeRefl n c x)‖ = ‖fderiv ℝ (fun y => min (f y) (f (planeRefl n c y))) x‖ := by
    rw [← norm_fderiv_comp_planeRefl hn]
    have h4 : (fun y => min (f (planeRefl n c y)) (f (planeRefl n c (planeRefl n c y)))) = fun y => min (f y) (f (planeRefl n c y)) := by
      funext y
      rw [planeRefl_planeRefl hn, min_comm]
    rw [h4]
  rw [h1.fderiv_eq, h2.fderiv_eq, h3, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← norm_fderiv_comp_planeRefl hn c f x, sq_fderiv_max_min hf.continuous hR.continuous d₁ d₂ d₃]

end MagneticThreshold

end
