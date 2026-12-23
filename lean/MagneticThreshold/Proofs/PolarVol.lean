/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.PolarLip

/-! # Polarization keeps volumes and moves values towards the origin -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {n : E3} {c : ℝ}

theorem measurable_inner_left (n : E3) : Measurable fun x : E3 => ⟪x, n⟫ := (continuous_id.inner continuous_const).measurable

theorem measurable_planeRefl (n : E3) (c : ℝ) : Measurable (planeRefl n c) := by
  have h : Continuous (planeRefl n c) := by
    unfold planeRefl
    fun_prop
  exact h.measurable

theorem polarize_measurable {f : E3 → ℝ} (hf : Measurable f) : Measurable (polarize n c f) := by
  unfold polarize
  exact Measurable.ite (measurableSet_le (measurable_inner_left n) measurable_const) (hf.max (hf.comp (measurable_planeRefl n c)))
    (hf.min (hf.comp (measurable_planeRefl n c)))

/-- The plane of the reflection is a null set. -/
theorem volume_plane (hn : ‖n‖ = 1) (c : ℝ) : volume {x : E3 | ⟪x, n⟫ = c} = 0 := by
  have h1 : MeasurableSet {x : E3 | ⟪x, n⟫ = c} := measurable_inner_left n (measurableSet_singleton c)
  have hne : (fun x : E3 => ⟪x, n⟫ - c) ≠ 0 := by
    intro h0
    have h2 := congrFun h0 ((c + 1) • n)
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, Pi.zero_apply] at h2
    norm_num at h2
  let L : E3 →ₗ[ℝ] ℝ := (innerSL ℝ n).toLinearMap
  have hL : ∀ x, L x = ⟪x, n⟫ := fun x => (real_inner_comm x n).symm ▸ rfl
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro h0
    have h2 : n ∈ LinearMap.ker L := h0 ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hL, real_inner_self_eq_norm_sq, hn] at h2
    norm_num at h2
  have h3 := Measure.addHaar_submodule (volume : Measure E3) (LinearMap.ker L) hker
  have h4 : {x : E3 | ⟪x, n⟫ = c} = (fun x => x + (-c) • n) ⁻¹' (LinearMap.ker L : Set E3) := by
    ext x
    simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hL, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    constructor <;> intro h <;> linarith
  rw [h4, measure_preimage_add_right, h3]

/-- The mirror image of an integral over one side is an integral over the other side. -/
theorem lintegral_side (hn : ‖n‖ = 1) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {x : E3 | ⟪x, n⟫ ≤ c}ᶜ, F x = ∫⁻ x in {x : E3 | ⟪x, n⟫ ≤ c}, F (planeRefl n c x) := by
  have hR := planeRefl_measurePreserving (c := c) hn
  have hm : MeasurableSet {x : E3 | ⟪x, n⟫ ≤ c} := measurableSet_le (measurable_inner_left n) measurable_const
  rw [← hR.setLIntegral_comp_preimage hm.compl hF]
  refine setLIntegral_congr ?_
  have h1 : ∀ᵐ x : E3, ⟪x, n⟫ ≠ c := measure_eq_zero_iff_ae_notMem.1 (volume_plane hn c)
  filter_upwards [h1] with x hx
  refine propext ?_
  change ¬ (⟪planeRefl n c x, n⟫ ≤ c) ↔ ⟪x, n⟫ ≤ c
  rw [inner_planeRefl hn, not_le]
  constructor
  · intro h; linarith
  · intro h; have := lt_of_le_of_ne h hx; linarith

/-- An integral over space as an integral over one side. -/
theorem lintegral_fold (hn : ‖n‖ = 1) (c : ℝ) {F : E3 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x = ∫⁻ x in {x : E3 | ⟪x, n⟫ ≤ c}, (F x + F (planeRefl n c x)) := by
  have hm : MeasurableSet {x : E3 | ⟪x, n⟫ ≤ c} := measurableSet_le (measurable_inner_left n) measurable_const
  rw [lintegral_add_left hF, ← lintegral_side hn hF, lintegral_add_compl _ hm]

theorem polarize_left {f : E3 → ℝ} {x : E3} (hx : ⟪x, n⟫ ≤ c) : polarize n c f x = max (f x) (f (planeRefl n c x)) := if_pos hx

/-- At the mirror image of a point of the first side stands the smaller value. -/
theorem polarize_right (hn : ‖n‖ = 1) {f : E3 → ℝ} {x : E3} (hx : ⟪x, n⟫ ≤ c) :
    polarize n c f (planeRefl n c x) = min (f x) (f (planeRefl n c x)) := by
  rcases hx.lt_or_eq with h | h
  · rw [polarize, if_neg (by rw [inner_planeRefl hn]; linarith), planeRefl_planeRefl hn, min_comm]
  · rw [planeRefl_of_mem h, polarize, if_pos hx, planeRefl_of_mem h, max_self, min_self]

theorem volume_polarize {n : E3} (hn : ‖n‖ = 1) (c : ℝ) {f : E3 → ℝ} (hf : Continuous f) (s : ℝ) :
    volume {x | s < polarize n c f x} = volume {x | s < f x} := by
  have h1 : ∀ {g : E3 → ℝ}, Measurable g → volume {x | s < g x} = ∫⁻ x in {x : E3 | ⟪x, n⟫ ≤ c},
      ((Ioi s).indicator (fun _ => (1 : ℝ≥0∞)) (g x) + (Ioi s).indicator (fun _ => (1 : ℝ≥0∞)) (g (planeRefl n c x))) := by
    intro g hg
    have h2 : Measurable fun x => (Ioi s).indicator (fun _ => (1 : ℝ≥0∞)) (g x) := (measurable_const.indicator measurableSet_Ioi).comp hg
    rw [← lintegral_fold hn c h2]
    have h3 : (fun x => (Ioi s).indicator (fun _ => (1 : ℝ≥0∞)) (g x)) = {x | s < g x}.indicator fun _ => 1 := rfl
    rw [h3, lintegral_indicator (measurableSet_lt measurable_const hg), setLIntegral_const, one_mul]
  rw [h1 (polarize_measurable hf.measurable), h1 hf.measurable]
  refine setLIntegral_congr_fun (measurableSet_le (measurable_inner_left n) measurable_const) fun x hx => ?_
  beta_reduce
  rw [polarize_left hx, polarize_right hn hx]
  rcases le_total (f x) (f (planeRefl n c x)) with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

theorem moment_polarize {n : E3} (hn : ‖n‖ = 1) {c : ℝ} (hc : 0 < c) {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (hf₀ : ∀ x, 0 ≤ f x)
    {r : ℝ} (hr : 0 ≤ r) (hs : ∀ x, r < ‖x‖ → f x = 0) {x₀ : E3} (hx₀ : ⟪x₀, n⟫ < c) (hlt : f x₀ < f (planeRefl n c x₀)) :
    ∫ x, polarize n c f x * ‖x‖ ^ 2 < ∫ x, f x * ‖x‖ ^ 2 := by
  have hp := polarize_lipschitz hn c hf
  have hp₀ := polarize_nonneg (n := n) (c := c) hf₀
  have hps := polarize_supp hn hc.le hf₀ hr hs
  have hint : ∀ {g : E3 → ℝ}, Continuous g → (∀ x, r < ‖x‖ → g x = 0) → Integrable fun x => g x * ‖x‖ ^ 2 := by
    intro g hg hgs
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) r) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [hgs x hx, zero_mul]
  have hif := hint hf.continuous hs
  have hip := hint hp.continuous hps
  let H : Set E3 := {x : E3 | ⟪x, n⟫ ≤ c}
  have hm : MeasurableSet H := measurableSet_le (measurable_inner_left n) measurable_const
  let d : E3 → ℝ := fun x => (max (f x) (f (planeRefl n c x)) - f x) * (‖planeRefl n c x‖ ^ 2 - ‖x‖ ^ 2)
  have hcR : Continuous (planeRefl n c) := (planeRefl_isometry hn).continuous
  have hcf := hf.continuous
  have hdc : Continuous d := by fun_prop
  have hd₀ : ∀ x ∈ H, 0 ≤ d x := by
    intro x hx
    refine mul_nonneg (sub_nonneg.2 (le_max_left _ _)) ?_
    rw [norm_planeRefl_sq hn]
    have := mul_nonneg hc.le (sub_nonneg.2 (show ⟪x, n⟫ ≤ c from hx))
    linarith
  have key : ∫⁻ x, ENNReal.ofReal (f x * ‖x‖ ^ 2) = (∫⁻ x, ENNReal.ofReal (polarize n c f x * ‖x‖ ^ 2)) + ∫⁻ x in H, ENNReal.ofReal (d x) := by
    have hm1 : Measurable fun x => ENNReal.ofReal (f x * ‖x‖ ^ 2) := by fun_prop
    have hm2 : Measurable fun x => ENNReal.ofReal (polarize n c f x * ‖x‖ ^ 2) := by
      have := hp.continuous
      fun_prop
    rw [lintegral_fold hn c hm1, lintegral_fold hn c hm2, ← lintegral_add_right _ (by fun_prop)]
    refine setLIntegral_congr_fun hm fun x hx => ?_
    beta_reduce
    rw [polarize_left hx, polarize_right hn hx]
    have h1 := hf₀ x
    have h2 := hf₀ (planeRefl n c x)
    have h3 := hd₀ x hx
    have h4 : 0 ≤ max (f x) (f (planeRefl n c x)) := le_max_of_le_left h1
    have h5 : 0 ≤ min (f x) (f (planeRefl n c x)) := le_min h1 h2
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) h3]
    congr 1
    have h6 : min (f x) (f (planeRefl n c x)) = f x + f (planeRefl n c x) - max (f x) (f (planeRefl n c x)) := by
      have := min_add_max (f x) (f (planeRefl n c x))
      linarith
    simp only [d]
    rw [h6]
    ring
  have hpos : 0 < ∫⁻ x in H, ENNReal.ofReal (d x) := by
    have hdx : 0 < d x₀ := by
      refine mul_pos (sub_pos.2 (hlt.trans_le (le_max_right _ _))) ?_
      rw [norm_planeRefl_sq hn]
      have := mul_pos hc (sub_pos.2 hx₀)
      linarith
    have hopen : IsOpen ({x : E3 | ⟪x, n⟫ < c} ∩ {x | 0 < d x}) :=
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).inter (isOpen_lt continuous_const hdc)
    have h1 : 0 < volume ({x : E3 | ⟪x, n⟫ < c} ∩ {x | 0 < d x}) := hopen.measure_pos volume ⟨x₀, hx₀, hdx⟩
    rw [setLIntegral_pos_iff (by fun_prop)]
    refine h1.trans_le (measure_mono fun x hx => ⟨?_, (le_of_lt hx.1 : ⟪x, n⟫ ≤ c)⟩)
    exact (ENNReal.ofReal_pos.2 hx.2).ne'
  have h1 := ofReal_integral_eq_lintegral_ofReal hif (ae_of_all _ fun x => mul_nonneg (hf₀ x) (by positivity))
  have h2 := ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun x => mul_nonneg (hp₀ x) (by positivity))
  have h3 : ENNReal.ofReal (∫ x, polarize n c f x * ‖x‖ ^ 2) < ENNReal.ofReal (∫ x, f x * ‖x‖ ^ 2) := by
    rw [h1, h2, key]
    exact ENNReal.lt_add_right (h2 ▸ ENNReal.ofReal_ne_top) hpos.ne'
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun x => mul_nonneg (hp₀ x) (by positivity))).1 h3

end MagneticThreshold

end
