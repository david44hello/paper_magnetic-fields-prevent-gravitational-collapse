/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass
public import MagneticThreshold.Proofs.FilAPolar

/-! # Step 4: the integral of the comparison density -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

/-- `1 / max(sm, r)²` for `r < 1`, and `0` for larger `r`. -/
def scaleKernel (sm r : ℝ) : ℝ≥0∞ := (Iio 1).indicator (fun r => ENNReal.ofReal (1 / max sm r ^ 2)) r

theorem measurable_scaleKernel (sm : ℝ) : Measurable (scaleKernel sm) :=
  Measurable.indicator (by fun_prop) measurableSet_Iio

/-- The integral of the kernel over the plane is `π + 2 π log (1 / sm)`. -/
theorem lintegral_scaleKernel {sm : ℝ} (hsm : 0 < sm) (hsm1 : sm ≤ 1) (y : E2) :
    ∫⁻ x, scaleKernel sm ‖x - y‖ ≤ ENNReal.ofReal (2 * Real.pi * Real.log (1 / sm) + Real.pi) := by
  have hpi := Real.pi_pos
  have hm : Measurable fun x : E2 => scaleKernel sm ‖x - y‖ := (measurable_scaleKernel sm).comp (by fun_prop)
  have hlog : 0 ≤ Real.log (1 / sm) := Real.log_nonneg (by rw [le_div_iff₀ hsm]; simpa using hsm1)
  rw [lintegral_pol_iterated y hm]
  have h1 : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * scaleKernel sm ‖y + pol r θ - y‖ ≤
      (Ioc 0 sm).indicator (fun _ => ENNReal.ofReal (2 * Real.pi / sm ^ 2) * ENNReal.ofReal r) r +
        (Ioc sm 1).indicator (fun _ => ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / r)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    simp_rw [add_sub_cancel_left, norm_pol hr0.le]
    rw [setLIntegral_const, Real.volume_Ioo]
    have h2 : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [h2]
    by_cases h3 : r ∈ Iio (1 : ℝ)
    swap
    · rw [scaleKernel, indicator_of_notMem h3]; simp
    have h3' : r < 1 := h3
    rw [scaleKernel, indicator_of_mem h3]
    rcases le_or_gt r sm with h4 | h4
    · have h5 : r ∈ Ioc 0 sm := ⟨hr0, h4⟩
      rw [indicator_of_mem h5, max_eq_left h4, ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine le_add_right (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      ring
    · have h5 : r ∈ Ioc sm 1 := ⟨h4, h3'.le⟩
      have h6 : r * (1 / r ^ 2) * (2 * Real.pi) = 2 * Real.pi * (1 / r) := by field_simp
      rw [indicator_of_mem h5, max_eq_right h4.le, ← ENNReal.ofReal_mul hr0.le, ← ENNReal.ofReal_mul (by positivity), h6,
        ENNReal.ofReal_mul (p := 2 * Real.pi) (by positivity)]
      exact le_add_left le_rfl
  refine (setLIntegral_mono' measurableSet_Ioi h1).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  have e1 : ∀ r : ℝ, (Ioc 0 sm).indicator (fun _ => ENNReal.ofReal (2 * Real.pi / sm ^ 2) * ENNReal.ofReal r) r =
      (Ioc 0 sm).indicator (fun r => ENNReal.ofReal (2 * Real.pi / sm ^ 2) * ENNReal.ofReal r) r := fun r => rfl
  have e2 : ∀ r : ℝ, (Ioc sm 1).indicator (fun _ => ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / r)) r =
      (Ioc sm 1).indicator (fun r => ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / r)) r := fun r => rfl
  simp_rw [e1, e2]
  rw [lintegral_add_left (Measurable.indicator (by fun_prop) measurableSet_Ioc), lintegral_indicator measurableSet_Ioc,
    lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_one_div hsm hsm1]
  have e3 : ∫⁻ r in Ioc 0 sm, ENNReal.ofReal r = ENNReal.ofReal (sm ^ 2 / 2) := by
    have hii : IntervalIntegrable (fun r : ℝ => r) volume 0 sm := continuous_id.intervalIntegrable _ _
    have hval : ∫ r in (0 : ℝ)..sm, r = sm ^ 2 / 2 := by rw [integral_id]; ring
    rw [← hval, intervalIntegral.integral_of_le hsm.le,
      ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsm.le).1 hii)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hr.1.le
  rw [e3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

theorem gamma_bound (ν : Measure E2) [IsFiniteMeasure ν] {m₀ sm : ℝ} {s₀ : E2 → ℝ} (h : IsScale ν m₀ sm s₀) (S : Set E2) :
    ∫⁻ x in S, ENNReal.ofReal (m₀ / s₀ x ^ 2) ≤
      ν univ * ENNReal.ofReal (2 * Real.pi * Real.log (1 / sm) + Real.pi) + ENNReal.ofReal m₀ * volume S := by
  have hsm := h.sm_pos
  have hsm1 : sm ≤ 1 := (h.sm_le 0).trans (h.le_one 0)
  have hK : Measurable fun p : E2 × E2 => scaleKernel sm ‖p.1 - p.2‖ := (measurable_scaleKernel sm).comp (by fun_prop)
  have hx : ∀ x, ENNReal.ofReal (m₀ / s₀ x ^ 2) ≤ (∫⁻ y, scaleKernel sm ‖x - y‖ ∂ν) + ENNReal.ofReal m₀ := by
    intro x
    have hpos : 0 < s₀ x := hsm.trans_le (h.sm_le x)
    rcases (h.le_one x).eq_or_lt with h1 | h1
    · rw [h1]; simp
    refine le_add_right ?_
    calc ENNReal.ofReal (m₀ / s₀ x ^ 2) = ∫⁻ y in Metric.ball x (s₀ x), ENNReal.ofReal (1 / s₀ x ^ 2) ∂ν := by
          rw [setLIntegral_const, ← ofReal_measureReal (μ := ν) (s := Metric.ball x (s₀ x)), ← ENNReal.ofReal_mul (by positivity)]
          have h2 : ν.real (Metric.ball x (s₀ x)) = m₀ := h.mass_eq x h1
          rw [h2]; congr 1; ring
      _ ≤ ∫⁻ y in Metric.ball x (s₀ x), scaleKernel sm ‖x - y‖ ∂ν := by
          refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy => ?_
          rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
          have h3 : ‖x - y‖ ∈ Iio (1 : ℝ) := hy.trans h1
          rw [scaleKernel, indicator_of_mem h3]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : max sm ‖x - y‖ ≤ s₀ x := max_le (h.sm_le x) hy.le
          have h5 : 0 < max sm ‖x - y‖ := lt_max_of_lt_left hsm
          gcongr
      _ ≤ _ := setLIntegral_le_lintegral _ _
  refine (lintegral_mono hx).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  refine add_le_add ((setLIntegral_le_lintegral _ _).trans ?_) le_rfl
  rw [lintegral_lintegral_swap (f := fun x y => scaleKernel sm ‖x - y‖) hK.aemeasurable]
  refine (lintegral_mono fun y => lintegral_scaleKernel hsm hsm1 y).trans ?_
  rw [lintegral_const, mul_comm]

end FilA

end MagneticThreshold

end
