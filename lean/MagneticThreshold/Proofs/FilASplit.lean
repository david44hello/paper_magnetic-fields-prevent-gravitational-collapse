/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass

/-! # Step 2: gravity by scales -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem log_split {a r : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.posLog (1 / r)) ≤ ENNReal.ofReal (Real.posLog (a / r)) +
      ∫⁻ s in Ioo a 1, (Iio s).indicator (fun _ => ENNReal.ofReal (1 / s)) r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases le_or_gt 1 r with h1 | h1
  · have : Real.posLog (1 / r) = 0 := by
      rw [Real.posLog, max_eq_left]
      exact Real.log_nonpos (by positivity) (by rw [div_le_one hr]; exact h1)
    rw [this, ENNReal.ofReal_zero]
    exact zero_le
  set b := max a r with hb
  have hb0 : 0 < b := lt_max_of_lt_left ha
  have hb1 : b ≤ 1 := max_le ha1 h1.le
  have e1 : Real.posLog (1 / r) = Real.posLog (a / r) + Real.log (1 / b) := by
    have h2 : Real.posLog (1 / r) = Real.log (1 / r) := by
      rw [Real.posLog, max_eq_right]
      exact Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
    rw [h2, Real.log_div one_ne_zero hr.ne', Real.log_div one_ne_zero hb0.ne']
    rcases le_total a r with h | h
    · have h3 : Real.posLog (a / r) = 0 := by
        rw [Real.posLog, max_eq_left]
        exact Real.log_nonpos (by positivity) (by rw [div_le_one hr]; exact h)
      rw [h3, hb, max_eq_right h]; ring
    · have h3 : Real.posLog (a / r) = Real.log (a / r) := by
        rw [Real.posLog, max_eq_right]
        exact Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
      rw [h3, hb, max_eq_left h, Real.log_div ha.ne' hr.ne']; ring
  have hval := (lintegral_one_div_Ioo hb0 hb1).symm
  rw [e1, ENNReal.ofReal_add Real.posLog_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hb0]; linarith)), hval]
  refine add_le_add le_rfl ?_
  calc ∫⁻ s in Ioo b 1, ENNReal.ofReal (1 / s) = ∫⁻ s in Ioo b 1, (Iio s).indicator (fun _ => ENNReal.ofReal (1 / s)) r := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs' => ?_
        have : r ∈ Iio s := (le_max_right a r).trans_lt hs'.1
        simp [indicator_of_mem this]
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_left (le_max_left a r))

theorem split_scales (ν : Measure E2) [IsFiniteMeasure ν] {m₀ sm : ℝ} {s₀ : E2 → ℝ} (h : IsScale ν m₀ sm s₀) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.posLog (1 / ‖x - y‖)) ∂ν ∂ν ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.posLog (s₀ x / ‖x - y‖)) ∂ν ∂ν) +
        ∫⁻ x, (∫⁻ s in Ioo (s₀ x) 1, ENNReal.ofReal (dm ν x s / s)) ∂ν := by
  have hpos : ∀ x, 0 < s₀ x := fun x => h.sm_pos.trans_le (h.sm_le x)
  have hs0 := h.lip.continuous.measurable
  have hm : Measurable fun p : E2 × E2 => ENNReal.ofReal (Real.posLog (s₀ p.1 / ‖p.1 - p.2‖)) := by
    unfold Real.posLog; fun_prop
  rw [← lintegral_add_left hm.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  have hmx : Measurable fun y : E2 => ENNReal.ofReal (Real.posLog (s₀ x / ‖x - y‖)) := by
    unfold Real.posLog; fun_prop
  refine (lintegral_mono fun y => log_split (hpos x) (h.le_one x) (norm_nonneg (x - y))).trans ?_
  rw [lintegral_add_left hmx]
  refine add_le_add le_rfl ?_
  have hj : Measurable fun p : E2 × ℝ => (Iio p.2).indicator (fun _ => ENNReal.ofReal (1 / p.2)) ‖x - p.1‖ := by
    have hS : MeasurableSet {p : E2 × ℝ | ‖x - p.1‖ < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
    have : (fun p : E2 × ℝ => (Iio p.2).indicator (fun _ => ENNReal.ofReal (1 / p.2)) ‖x - p.1‖) =
        {p : E2 × ℝ | ‖x - p.1‖ < p.2}.indicator fun p => ENNReal.ofReal (1 / p.2) := by
      ext p; simp [indicator]
    rw [this]
    exact Measurable.indicator (by fun_prop) hS
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  have hs' : 0 < s := (hpos x).trans hs.1
  have : ∀ y : E2, (Iio s).indicator (fun _ => ENNReal.ofReal (1 / s)) ‖x - y‖ =
      (Metric.ball x s).indicator (fun _ => ENNReal.ofReal (1 / s)) y := by
    intro y; simp [indicator, dist_eq_norm, norm_sub_rev]
  simp_rw [this]
  rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet, dm, div_eq_mul_one_div (ν.real _), mul_comm (ν.real _),
    ENNReal.ofReal_mul (by positivity), ofReal_measureReal]

end FilA

end MagneticThreshold

end
