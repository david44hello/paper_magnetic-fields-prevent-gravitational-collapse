/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass
public import MagneticThreshold.Proofs.FilAPolar

/-! # Step 3: small scales -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

/-- `q log⁺ T ≤ q log⁺ q + T`. -/
theorem young_posLog {q T : ℝ} (hq : 0 ≤ q) (hT : 0 ≤ T) : q * Real.posLog T ≤ q * Real.posLog q + T := by
  rcases hq.eq_or_lt with h0 | h0
  · rw [← h0]; simpa using hT
  rcases le_or_gt T 1 with h1 | h1
  · have : Real.posLog T = 0 := by
      rw [Real.posLog, max_eq_left]
      exact Real.log_nonpos hT h1
    rw [this, mul_zero]
    have := Real.posLog_nonneg (x := q)
    positivity
  have hT0 : 0 < T := by linarith
  have h2 : Real.posLog T = Real.log T := by
    rw [Real.posLog, max_eq_right]
    exact Real.log_nonneg h1.le
  have h3 := Real.log_le_sub_one_of_pos (div_pos hT0 h0)
  rw [Real.log_div hT0.ne' h0.ne'] at h3
  have h4 : Real.log q ≤ Real.posLog q := le_max_right _ _
  have h5 : q * (T / q) = T := by field_simp
  rw [h2]
  have h6 : q * Real.log T ≤ q * (Real.posLog q + (T / q - 1)) := by gcongr; linarith
  nlinarith

/-- The logarithm on the small scales, split at half the radius. -/
theorem log_halves {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ENNReal.ofReal (Real.posLog (a / r)) ≤ (Iio a).indicator (fun _ => ENNReal.ofReal (Real.log 2)) r +
      (Iio (a / 2)).indicator (fun r => ENNReal.ofReal (Real.posLog (a / (2 * r)))) r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt a r with h1 | h1
  · have : Real.posLog (a / r) = 0 := by
      rw [Real.posLog, max_eq_left]
      exact Real.log_nonpos (by positivity) (by rw [div_le_one hr]; exact h1)
    rw [this, ENNReal.ofReal_zero]; exact zero_le
  have hr1 : r ∈ Iio a := h1
  have e1 : Real.log (a / r) = Real.log 2 + Real.log (a / (2 * r)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  have e2 : Real.posLog (a / r) = Real.log (a / r) := by
    rw [Real.posLog, max_eq_right]
    exact Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  rw [indicator_of_mem hr1, e2, e1]
  by_cases h3 : r ∈ Iio (a / 2)
  · rw [indicator_of_mem h3, ← ENNReal.ofReal_add h2.le Real.posLog_nonneg]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_max_right _ _))
  · rw [indicator_of_notMem h3, add_zero]
    have h4 : a / 2 ≤ r := not_lt.1 h3
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.log (a / (2 * r)) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    linarith

theorem lintegral_inv_ball (x : E2) {a c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ y in Metric.ball x a, ENNReal.ofReal (c / ‖x - y‖) = ENNReal.ofReal (2 * Real.pi * a * c) := by
  have hpi := Real.pi_pos
  have hm : Measurable ((Metric.ball x a).indicator fun y => ENNReal.ofReal (c / ‖x - y‖)) :=
    Measurable.indicator (by fun_prop) Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_pol_iterated x hm]
  have h1 : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
      (Metric.ball x a).indicator (fun y => ENNReal.ofReal (c / ‖x - y‖)) (x + pol r θ) =
      (Iio a).indicator (fun _ => ENNReal.ofReal (c * (2 * Real.pi))) r := by
    intro r hr
    have hr : 0 < r := hr
    have h2 : ∀ θ, ‖x - (x + pol r θ)‖ = r := fun θ => by rw [sub_add_cancel_left, norm_neg, norm_pol hr.le]
    have h3 : ∀ θ, x + pol r θ ∈ Metric.ball x a ↔ r ∈ Iio a := fun θ => by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, h2, mem_Iio]
    by_cases h4 : r ∈ Iio a
    · have h5 : ∀ θ, ENNReal.ofReal r * (Metric.ball x a).indicator (fun y => ENNReal.ofReal (c / ‖x - y‖)) (x + pol r θ) = ENNReal.ofReal c := by
        intro θ
        rw [indicator_of_mem ((h3 θ).2 h4), h2, ← ENNReal.ofReal_mul hr.le]
        congr 1; field_simp
      simp_rw [h5]
      rw [indicator_of_mem h4, setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hc]
      congr 1; ring
    · have h5 : ∀ θ, ENNReal.ofReal r * (Metric.ball x a).indicator (fun y => ENNReal.ofReal (c / ‖x - y‖)) (x + pol r θ) = 0 := by
        intro θ
        rw [indicator_of_notMem (fun h => h4 ((h3 θ).1 h)), mul_zero]
      simp_rw [h5]
      rw [indicator_of_notMem h4, lintegral_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    setLIntegral_const, inter_comm, Ioi_inter_Iio, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem small_scales {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) {m₀ sm : ℝ} (hm₀ : 0 < m₀) {s₀ : E2 → ℝ}
    (h : IsScale (massMeasure ρ) m₀ sm s₀) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.posLog (s₀ x / ‖x - y‖)) ∂(massMeasure ρ) ∂(massMeasure ρ) ≤
      ENNReal.ofReal m₀ * ((∫⁻ y, ENNReal.ofReal (Real.posLog (ρ y * s₀ y ^ 2 / m₀)) ∂(massMeasure ρ)) + 7 * massMeasure ρ univ) := by
  have hfin := massMeasure_finite hρ₀ hρ
  have hpi := Real.pi_pos
  set ν := massMeasure ρ with hν
  have hsmeas := h.lip.continuous.measurable
  have hpos : ∀ x, 0 < s₀ x := fun x => h.sm_pos.trans_le (h.sm_le x)
  have hlip : ∀ x y, s₀ x ≤ s₀ y + ‖x - y‖ := fun x y => by
    have h1 := h.lip.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
    have := le_abs_self (s₀ x - s₀ y)
    linarith
  set Ψ : E2 → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.posLog (ρ y * s₀ y ^ 2 / m₀)) with hΨ
  have hΨv : AEMeasurable Ψ volume := by
    have h1 : Measurable Real.posLog := by unfold Real.posLog; fun_prop
    exact (h1.comp_aemeasurable ((hρ.aestronglyMeasurable.aemeasurable.mul (hsmeas.pow_const 2).aemeasurable).div_const _)).ennreal_ofReal
  have hΨm : AEMeasurable Ψ ν := hΨv.mono_ac (massMeasure_ac ρ)
  have hx : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.posLog (s₀ x / ‖x - y‖)) ∂ν ≤
      ENNReal.ofReal (7 * m₀) + ∫⁻ y, (Metric.ball x (s₀ x / 2)).indicator Ψ y ∂ν := by
    intro x
    set a := s₀ x with ha
    have ha0 : 0 < a := hpos x
    have e1 : ∀ y, ENNReal.ofReal (Real.posLog (a / ‖x - y‖)) ≤ (Metric.ball x a).indicator (fun _ => ENNReal.ofReal (Real.log 2)) y +
        (Metric.ball x (a / 2)).indicator (fun y => ENNReal.ofReal (Real.posLog (a / (2 * ‖x - y‖)))) y := by
      intro y
      have e2 : ∀ t, y ∈ Metric.ball x t ↔ ‖x - y‖ ∈ Iio t := fun t => by rw [Metric.mem_ball, dist_comm, dist_eq_norm, mem_Iio]
      refine (log_halves ha0 (norm_nonneg (x - y))).trans (le_of_eq ?_)
      congr 1
      · by_cases h1 : y ∈ Metric.ball x a
        · rw [indicator_of_mem h1, indicator_of_mem ((e2 a).1 h1)]
        · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 ((e2 a).2 h2)]
      · by_cases h1 : y ∈ Metric.ball x (a / 2)
        · rw [indicator_of_mem h1, indicator_of_mem ((e2 _).1 h1)]
        · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 ((e2 _).2 h2)]
    refine (lintegral_mono e1).trans ?_
    rw [lintegral_add_left (measurable_const.indicator Metric.isOpen_ball.measurableSet),
      lintegral_indicator_const Metric.isOpen_ball.measurableSet]
    have e3 : ν (Metric.ball x a) ≤ ENNReal.ofReal m₀ := by
      rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (h.mass_le x)
    have hpl : Measurable fun y : E2 => ENNReal.ofReal (Real.posLog (a / (2 * ‖x - y‖))) := by
      unfold Real.posLog; fun_prop
    have e4 : ∫⁻ y, (Metric.ball x (a / 2)).indicator (fun y => ENNReal.ofReal (Real.posLog (a / (2 * ‖x - y‖)))) y ∂ν ≤
        ENNReal.ofReal (2 * Real.pi * m₀) + ∫⁻ y, (Metric.ball x (a / 2)).indicator Ψ y ∂ν := by
      rw [lintegral_mass_mul hρ (hpl.indicator Metric.isOpen_ball.measurableSet).aemeasurable,
        lintegral_mass_mul hρ (hΨv.indicator Metric.isOpen_ball.measurableSet)]
      have e5 : ENNReal.ofReal (2 * Real.pi * m₀) =
          ∫⁻ y, (Metric.ball x (a / 2)).indicator (fun y => ENNReal.ofReal (2 * m₀ / a / ‖x - y‖)) y := by
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_inv_ball x (by positivity)]
        congr 1; field_simp
      rw [e5, ← lintegral_add_left (Measurable.indicator (by fun_prop) Metric.isOpen_ball.measurableSet)]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ Metric.ball x (a / 2)
      swap
      · simp only [indicator_of_notMem hy, mul_zero, add_zero]; exact le_rfl
      simp only [indicator_of_mem hy, hΨ]
      rw [← ENNReal.ofReal_mul (hρ₀ y), ← ENNReal.ofReal_mul (hρ₀ y), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (hρ₀ y) Real.posLog_nonneg)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hr : ‖x - y‖ < a / 2 := by rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy; exact hy
      have hsy : a / 2 < s₀ y := by have := hlip x y; linarith
      have hsy0 := hpos y
      have hT : 0 ≤ a / (2 * ‖x - y‖) := by positivity
      have hq : 0 ≤ ρ y * s₀ y ^ 2 / m₀ := by have := hρ₀ y; positivity
      have e6 := young_posLog hq hT
      have e7 := mul_le_mul_of_nonneg_left e6 (show 0 ≤ m₀ / s₀ y ^ 2 by positivity)
      have e8 : ∀ z, m₀ / s₀ y ^ 2 * (ρ y * s₀ y ^ 2 / m₀ * z) = ρ y * z := fun z => by field_simp
      rw [mul_add, e8, e8] at e7
      have e9 : m₀ / s₀ y ^ 2 * (a / (2 * ‖x - y‖)) ≤ 2 * m₀ / a / ‖x - y‖ := by
        have e10 : m₀ / s₀ y ^ 2 ≤ m₀ / (a / 2) ^ 2 := by gcongr
        refine (mul_le_mul_of_nonneg_right e10 hT).trans (le_of_eq ?_)
        rcases (norm_nonneg (x - y)).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · field_simp
      linarith
    refine (add_le_add (mul_le_mul_right e3 _) e4).trans ?_
    rw [← add_assoc, ← ENNReal.ofReal_mul (Real.log_nonneg (by norm_num)),
      ← ENNReal.ofReal_add (mul_nonneg (Real.log_nonneg (by norm_num)) hm₀.le) (by positivity)]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h1 := Real.log_two_lt_d9
    have h2 := Real.pi_lt_d4
    nlinarith
  refine (lintegral_mono hx).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const]
  have hS : MeasurableSet {p : E2 × E2 | ‖p.1 - p.2‖ < s₀ p.1 / 2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have hswap : ∫⁻ x, ∫⁻ y, (Metric.ball x (s₀ x / 2)).indicator Ψ y ∂ν ∂ν ≤ ENNReal.ofReal m₀ * ∫⁻ y, Ψ y ∂ν := by
    have hae : AEMeasurable (Function.uncurry fun x y => (Metric.ball x (s₀ x / 2)).indicator Ψ y) (ν.prod ν) := by
      have e1 : (Function.uncurry fun x y => (Metric.ball x (s₀ x / 2)).indicator Ψ y) =
          {p : E2 × E2 | ‖p.1 - p.2‖ < s₀ p.1 / 2}.indicator fun p => Ψ p.2 := by
        ext ⟨x, y⟩
        have e2 : y ∈ Metric.ball x (s₀ x / 2) ↔ (x, y) ∈ {p : E2 × E2 | ‖p.1 - p.2‖ < s₀ p.1 / 2} := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm]; rfl
        by_cases h1 : y ∈ Metric.ball x (s₀ x / 2)
        · rw [indicator_of_mem (e2.1 h1)]; exact indicator_of_mem h1 _
        · rw [indicator_of_notMem fun h2 => h1 (e2.2 h2)]; exact indicator_of_notMem h1 _
      rw [e1]
      exact (hΨm.comp_snd).indicator hS
    rw [lintegral_lintegral_swap hae, ← lintegral_const_mul'' _ hΨm]
    refine lintegral_mono fun y => ?_
    have e3 : ∀ x, (Metric.ball x (s₀ x / 2)).indicator Ψ y ≤ (Metric.ball y (s₀ y)).indicator (fun _ => Ψ y) x := by
      intro x
      by_cases h1 : y ∈ Metric.ball x (s₀ x / 2)
      · have h2 : x ∈ Metric.ball y (s₀ y) := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm] at h1
          rw [Metric.mem_ball, dist_eq_norm]
          have := hlip x y
          linarith
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · rw [indicator_of_notMem h1]; exact zero_le
    refine (lintegral_mono e3).trans ?_
    rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet, mul_comm]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (h.mass_le y)
  refine (add_le_add le_rfl hswap).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  ring

end FilA

end MagneticThreshold

end
