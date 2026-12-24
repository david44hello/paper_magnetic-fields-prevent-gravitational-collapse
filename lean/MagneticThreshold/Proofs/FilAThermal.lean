/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAGamma
public import MagneticThreshold.Proofs.FilAMass

/-! # Step 4: the thermal energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

/-- The comparison density `m₀ / s₀²` is integrable over a set of finite measure. -/
theorem integrableOn_comparison {ν : Measure E2} {m₀ sm : ℝ} (hm₀ : 0 < m₀) {s₀ : E2 → ℝ} (h : IsScale ν m₀ sm s₀) {S : Set E2}
    (hS : volume S < ⊤) : IntegrableOn (fun x => m₀ / s₀ x ^ 2) S := by
  have hsm := h.sm_pos
  refine Measure.integrableOn_of_bounded (M := m₀ / sm ^ 2) hS.ne
    ((h.lip.continuous.measurable.pow_const 2).const_div m₀).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h1 := h.sm_le x
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

/-- The pointwise inequality behind the bound of the thermal energy. -/
theorem thermal_pointwise {r s m₀ a : ℝ} (hr : 0 < r) (hs : 0 < s) (hm₀ : 0 < m₀) (ha : 1 ≤ a) :
    r * Real.posLog (r * s ^ 2 / m₀) + 2 * (r * Real.log (1 / s)) + r * Real.log m₀ - r * Real.log a - m₀ / s ^ 2 / a ≤
      r * Real.log r := by
  have ha0 : 0 < a := by linarith
  set t := r * s ^ 2 / m₀ with ht
  have ht0 : 0 < t := by positivity
  have e1 : Real.log r = Real.log t + Real.log m₀ + 2 * Real.log (1 / s) := by
    rw [ht, Real.log_div (by positivity) hm₀.ne', Real.log_mul hr.ne' (by positivity), Real.log_pow, Real.log_div one_ne_zero hs.ne',
      Real.log_one]
    push_cast; ring
  have e2 : Real.posLog t ≤ Real.log t + Real.log a + 1 / (a * t) := by
    have h1 : 0 ≤ Real.log a := Real.log_nonneg ha
    have h2 : 0 ≤ 1 / (a * t) := by positivity
    refine max_le ?_ (by linarith)
    have h3 := Real.add_one_le_exp (Real.log (1 / (a * t)))
    rw [Real.exp_log (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_mul ha0.ne' ht0.ne', Real.log_one] at h3
    linarith
  have e3 : r * (1 / (a * t)) = m₀ / s ^ 2 / a := by rw [ht]; field_simp
  have e4 : r * Real.posLog t ≤ r * (Real.log t + Real.log a + 1 / (a * t)) := by gcongr
  rw [e1]
  nlinarith

theorem thermal_bound {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) (hth : Integrable fun x => ρ x * Real.log (ρ x))
    (harea : volume {x | 0 < ρ x} < ⊤) {m₀ sm : ℝ} (hm₀ : 0 < m₀) {s₀ : E2 → ℝ} (h : IsScale (massMeasure ρ) m₀ sm s₀) {a : ℝ} (ha : 1 ≤ a) :
    (∫ x, ρ x * Real.posLog (ρ x * s₀ x ^ 2 / m₀)) + 2 * (∫ x, ρ x * Real.log (1 / s₀ x)) + (∫ x, ρ x) * Real.log m₀
      - (∫ x, ρ x) * Real.log a
      - ((∫ x, ρ x) * (2 * Real.pi * Real.log (1 / sm) + Real.pi) + m₀ * volume.real {x | 0 < ρ x}) / a
      ≤ ∫ x, ρ x * Real.log (ρ x) := by
  have hfin := massMeasure_finite hρ₀ hρ
  have ha0 : 0 < a := by linarith
  have hpi := Real.pi_pos
  have hsm1 : sm ≤ 1 := (h.sm_le 0).trans (h.le_one 0)
  have hlog : 0 ≤ Real.log (1 / sm) := Real.log_nonneg (by rw [le_div_iff₀ h.sm_pos]; simpa using hsm1)
  have hM : 0 ≤ ∫ x, ρ x := integral_nonneg hρ₀
  set S := {x | 0 < ρ x} with hS
  have hSm : NullMeasurableSet S volume := nullMeasurableSet_lt aemeasurable_const hρ.aestronglyMeasurable.aemeasurable
  have hg := integrableOn_comparison hm₀ h harea
  -- the integral of the comparison density
  have hΓ : ∫ x in S, m₀ / s₀ x ^ 2 ≤ (∫ x, ρ x) * (2 * Real.pi * Real.log (1 / sm) + Real.pi) + m₀ * volume.real S := by
    have h1 := gamma_bound (massMeasure ρ) h S
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun x => by positivity), massMeasure_univ hρ₀ hρ,
      ← ofReal_measureReal (h := harea.ne), ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hm₀.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  obtain ⟨-, i1⟩ := integrable_pressure hρ₀ hρ hth hm₀ h
  have i2 := integrable_log_scale hρ₀ hρ h
  have i3 : Integrable (S.indicator fun x => m₀ / s₀ x ^ 2 / a) := (integrable_indicator_iff₀ hSm).2 (hg.div_const a)
  have j1 : Integrable fun x => ρ x * Real.posLog (ρ x * s₀ x ^ 2 / m₀) + 2 * (ρ x * Real.log (1 / s₀ x)) := i1.add (i2.const_mul 2)
  have j2 : Integrable fun x => ρ x * Real.posLog (ρ x * s₀ x ^ 2 / m₀) + 2 * (ρ x * Real.log (1 / s₀ x)) + ρ x * Real.log m₀ :=
    j1.add (hρ.mul_const _)
  have j3 : Integrable fun x => ρ x * Real.posLog (ρ x * s₀ x ^ 2 / m₀) + 2 * (ρ x * Real.log (1 / s₀ x)) + ρ x * Real.log m₀ -
      ρ x * Real.log a := j2.sub (hρ.mul_const _)
  have hle : ∫ x, (ρ x * Real.posLog (ρ x * s₀ x ^ 2 / m₀) + 2 * (ρ x * Real.log (1 / s₀ x)) + ρ x * Real.log m₀ - ρ x * Real.log a -
      S.indicator (fun x => m₀ / s₀ x ^ 2 / a) x) ≤ ∫ x, ρ x * Real.log (ρ x) := by
    refine integral_mono (j3.sub i3) hth fun x => ?_
    rcases (hρ₀ x).eq_or_lt with h0 | h0
    · have hx : x ∉ S := fun hx => by rw [hS, mem_ofPred_eq, ← h0] at hx; exact lt_irrefl _ hx
      simp only [indicator_of_notMem hx, ← h0]
      simp
    · have hx : x ∈ S := h0
      simp only [indicator_of_mem hx]
      exact thermal_pointwise h0 (h.sm_pos.trans_le (h.sm_le x)) hm₀ ha
  rw [integral_sub j3 i3, integral_sub j2 (hρ.mul_const _), integral_add j1 (hρ.mul_const _), integral_add i1 (i2.const_mul 2), integral_const_mul, integral_mul_const,
    integral_mul_const, integral_indicator₀ hSm, integral_div] at hle
  have h9 : (∫ x in S, m₀ / s₀ x ^ 2) / a ≤ ((∫ x, ρ x) * (2 * Real.pi * Real.log (1 / sm) + Real.pi) + m₀ * volume.real S) / a := by gcongr
  linarith

theorem log_scale_lower {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) {m₀ sm : ℝ} (hm₀ : 0 < m₀) {s₀ : E2 → ℝ}
    (h : IsScale (massMeasure ρ) m₀ sm s₀) :
    m₀ * (Real.log (1 / sm) - Real.log 4) ≤ ∫ x, ρ x * Real.log (1 / s₀ x) := by
  have hsm := h.sm_pos
  have hpos : ∀ x, 0 < s₀ x := fun x => hsm.trans_le (h.sm_le x)
  have h0 : ∀ x, 0 ≤ ρ x * Real.log (1 / s₀ x) := fun x =>
    mul_nonneg (hρ₀ x) (Real.log_nonneg (by rw [le_div_iff₀ (hpos x)]; simpa using h.le_one x))
  have hi := integrable_log_scale hρ₀ hρ h
  have h4 : Real.log (1 / sm) - Real.log 4 = Real.log (1 / (4 * sm)) := by
    rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; field_simp
  rw [h4]
  rcases le_or_gt 1 (4 * sm) with h5 | h5
  · have : Real.log (1 / (4 * sm)) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; exact h5)
    exact (mul_nonpos_of_nonneg_of_nonpos hm₀.le this).trans (integral_nonneg h0)
  obtain ⟨x, hx⟩ := h.attained
  have hm := h.mass_eq x (by linarith)
  rw [dm_mass hρ₀ hρ] at hm
  rw [← hm, ← integral_mul_const]
  refine le_trans ?_ (setIntegral_le_integral (s := Metric.ball x (s₀ x)) hi (ae_of_all _ h0))
  refine setIntegral_mono_on (hρ.integrableOn.mul_const _) hi.integrableOn Metric.isOpen_ball.measurableSet fun y hy => ?_
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (hρ₀ y)
  refine one_div_le_one_div_of_le (hpos y) ?_
  have h6 := h.lip.dist_le_mul y x
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h6
  have h7 : dist y x < s₀ x := hy
  have h8 := le_abs_self (s₀ y - s₀ x)
  linarith

end FilA

end MagneticThreshold

end
