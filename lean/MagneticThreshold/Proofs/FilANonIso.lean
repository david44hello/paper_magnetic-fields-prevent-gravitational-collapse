/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass

/-! # Step 5: the scales that are not isolated -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem shell_bound (ν : Measure E2) [IsFiniteMeasure ν] (x : E2) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((dm ν x (4 * s) - dm ν x (s / 4)) / s) ≤ ENNReal.ofReal (Real.log 16) * ν univ := by
  have hS : MeasurableSet {p : ℝ × E2 | p.1 / 4 ≤ dist p.2 x ∧ dist p.2 x < 4 * p.1} := by
    have h1 : MeasurableSet {p : ℝ × E2 | p.1 / 4 ≤ dist p.2 x} := measurableSet_le (by fun_prop) (by fun_prop)
    have h2 : MeasurableSet {p : ℝ × E2 | dist p.2 x < 4 * p.1} := measurableSet_lt (by fun_prop) (by fun_prop)
    exact h1.inter h2
  let f : ℝ × E2 → ℝ≥0∞ := {p : ℝ × E2 | p.1 / 4 ≤ dist p.2 x ∧ dist p.2 x < 4 * p.1}.indicator fun p => ENNReal.ofReal (1 / p.1)
  have hf : Measurable f := Measurable.indicator (by fun_prop) hS
  have h1 : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal ((dm ν x (4 * s) - dm ν x (s / 4)) / s) ≤ ∫⁻ y, f (s, y) ∂ν := by
    intro s hs
    have hs : 0 < s := hs
    have h2 : ∀ y, f (s, y) = (Metric.ball x (4 * s) \ Metric.ball x (s / 4)).indicator (fun _ => ENNReal.ofReal (1 / s)) y := by
      intro y
      have h3 : (s, y) ∈ {p : ℝ × E2 | p.1 / 4 ≤ dist p.2 x ∧ dist p.2 x < 4 * p.1} ↔ y ∈ Metric.ball x (4 * s) \ Metric.ball x (s / 4) := by
        constructor
        · rintro ⟨u, v⟩
          exact ⟨v, fun w => absurd (show dist y x < s / 4 from w) (not_lt.2 u)⟩
        · rintro ⟨u, v⟩
          exact ⟨not_lt.1 v, u⟩
      by_cases hy : y ∈ Metric.ball x (4 * s) \ Metric.ball x (s / 4)
      · rw [indicator_of_mem hy]
        exact indicator_of_mem (h3.2 hy) _
      · rw [indicator_of_notMem hy]
        exact indicator_of_notMem (fun h4 => hy (h3.1 h4)) _
    simp_rw [h2]
    rw [lintegral_indicator_const (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet), div_eq_mul_one_div, mul_comm,
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    have h3 : dm ν x (4 * s) - dm ν x (s / 4) = ν.real (Metric.ball x (4 * s) \ Metric.ball x (s / 4)) := by
      rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) Metric.isOpen_ball.measurableSet]
      rfl
    rw [h3, ofReal_measureReal]
  refine (setLIntegral_mono' measurableSet_Ioi h1).trans ?_
  rw [lintegral_lintegral_swap (f := fun s y => f (s, y)) hf.aemeasurable, ← lintegral_const]
  refine lintegral_mono fun y => ?_
  rcases (dist_nonneg (x := y) (y := x)).eq_or_lt with hr | hr
  · refine le_trans (le_of_eq ?_) zero_le
    rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0), lintegral_zero]
    intro s hs
    have hs : 0 < s := hs
    refine indicator_of_notMem ?_ _
    rintro ⟨h2, -⟩
    simp only [← hr] at h2
    linarith
  · have h4 : Real.log 16 = Real.log (4 * dist y x / (dist y x / 4)) := by
      congr 1; field_simp; norm_num
    rw [h4, ← lintegral_one_div (by positivity) (by linarith), ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Ioi (0 : ℝ) ∧ (s / 4 ≤ dist y x ∧ dist y x < 4 * s)
    · have h5 : s ∈ Ioc (dist y x / 4) (4 * dist y x) := ⟨by linarith [hs.2.2], by linarith [hs.2.1]⟩
      rw [indicator_of_mem hs.1, indicator_of_mem h5]
      exact indicator_le_self _ _ _
    · refine le_trans (le_of_eq ?_) zero_le
      by_cases h6 : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h6]
        have h8 : (s, y) ∉ {p : ℝ × E2 | p.1 / 4 ≤ dist p.2 x ∧ dist p.2 x < 4 * p.1} := fun h7 => hs ⟨h6, h7⟩
        exact indicator_of_notMem h8 _
      · exact indicator_of_notMem h6 _

theorem noniso_bound (ν : Measure E2) [IsFiniteMeasure ν] {m₀ sm d : ℝ} (hm₀ : 0 < m₀) (hd : 0 < d) {s₀ : E2 → ℝ}
    (h : IsScale ν m₀ sm s₀) (x : E2) :
    ∫⁻ s in Ioo (s₀ x) 1 ∩ {s | ¬ Iso ν m₀ d s₀ x s}, ENNReal.ofReal (dm ν x s / s) ≤
      ENNReal.ofReal (ν.real univ * (ν.real univ * Real.log 16) / (d * m₀)) := by
  have hpos : 0 < s₀ x := h.sm_pos.trans_le (h.sm_le x)
  have hM : 0 ≤ ν.real univ := measureReal_nonneg
  have hmeas : MeasurableSet (Ioo (s₀ x) 1 ∩ {s | ¬ Iso ν m₀ d s₀ x s}) :=
    measurableSet_Ioo.inter (measurableSet_iso ν m₀ d s₀ x).compl
  have h1 : ∀ s ∈ Ioo (s₀ x) 1 ∩ {s | ¬ Iso ν m₀ d s₀ x s}, ENNReal.ofReal (dm ν x s / s) ≤
      ENNReal.ofReal (ν.real univ / (d * m₀)) * ENNReal.ofReal ((dm ν x (4 * s) - dm ν x (s / 4)) / s) := by
    rintro s ⟨hs, hi⟩
    have hs0 : 0 < s := hpos.trans hs.1
    have h2 : d * m₀ < dm ν x (4 * s) - dm ν x (s / 4) := by
      by_contra h3
      exact hi ⟨hs.1, hs.2, by linarith⟩
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_div_assoc]
    gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h4 := dm_le_univ ν x s
    have h5 := dm_nonneg ν x s
    exact mul_le_mul h4 h2.le (by positivity) hM
  refine (setLIntegral_mono' hmeas h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h6 : ∫⁻ s in Ioo (s₀ x) 1 ∩ {s | ¬ Iso ν m₀ d s₀ x s}, ENNReal.ofReal ((dm ν x (4 * s) - dm ν x (s / 4)) / s) ≤
      ENNReal.ofReal (Real.log 16) * ν univ :=
    (lintegral_mono_set fun s hs => hpos.trans hs.1.1).trans (shell_bound ν x)
  refine (mul_le_mul_right h6 _).trans (le_of_eq ?_)
  rw [← ofReal_measureReal (μ := ν) (s := univ), ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end FilA

end MagneticThreshold

end
