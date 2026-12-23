/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilADefs

/-! # The measure with the density of the gas -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem massMeasure_ac (ρ : E2 → ℝ) : massMeasure ρ ≪ volume := withDensity_absolutelyContinuous _ _

theorem massMeasure_apply {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) {A : Set E2} (hA : MeasurableSet A) :
    massMeasure ρ A = ENNReal.ofReal (∫ x in A, ρ x) := by
  rw [massMeasure, withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal hρ.integrableOn (ae_of_all _ hρ₀)]

theorem massMeasure_real {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) {A : Set E2} (hA : MeasurableSet A) :
    (massMeasure ρ).real A = ∫ x in A, ρ x := by
  rw [Measure.real, massMeasure_apply hρ₀ hρ hA, ENNReal.toReal_ofReal (integral_nonneg fun x => hρ₀ x)]

theorem massMeasure_univ {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) :
    massMeasure ρ univ = ENNReal.ofReal (∫ x, ρ x) := by
  rw [massMeasure_apply hρ₀ hρ MeasurableSet.univ, setIntegral_univ]

theorem massMeasure_finite {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) : IsFiniteMeasure (massMeasure ρ) :=
  ⟨by rw [massMeasure_univ hρ₀ hρ]; exact ENNReal.ofReal_lt_top⟩

theorem lintegral_mass {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) {φ : E2 → ℝ} (hφ₀ : ∀ x, 0 ≤ φ x)
    (hφ : AEMeasurable φ volume) (hi : Integrable fun x => ρ x * φ x) :
    ∫⁻ x, ENNReal.ofReal (φ x) ∂(massMeasure ρ) = ENNReal.ofReal (∫ x, ρ x * φ x) := by
  rw [massMeasure, lintegral_withDensity_eq_lintegral_mul₀ hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hφ.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => mul_nonneg (hρ₀ x) (hφ₀ x))]
  exact lintegral_congr fun x => by simp [ENNReal.ofReal_mul (hρ₀ x)]

theorem lintegral_mass_mul {ρ : E2 → ℝ} (hρ : Integrable ρ) {g : E2 → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ x, g x ∂(massMeasure ρ) = ∫⁻ x, ENNReal.ofReal (ρ x) * g x := by
  rw [massMeasure, lintegral_withDensity_eq_lintegral_mul₀ hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal hg]
  rfl

theorem dm_mass {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) (x : E2) (s : ℝ) :
    dm (massMeasure ρ) x s = ∫ y in Metric.ball x s, ρ y := massMeasure_real hρ₀ hρ Metric.isOpen_ball.measurableSet

theorem lintegral_one_div {b c : ℝ} (hb : 0 < b) (hc : b ≤ c) :
    ∫⁻ s in Ioc b c, ENNReal.ofReal (1 / s) = ENNReal.ofReal (Real.log (c / b)) := by
  have hii : IntervalIntegrable (fun s : ℝ => 1 / s) volume b c := by
    refine intervalIntegral.intervalIntegrable_one_div (fun s hs' => ?_) continuousOn_id
    rw [uIcc_of_le hc] at hs'
    exact (hb.trans_le hs'.1).ne'
  rw [← integral_one_div_of_pos hb (hb.trans_le hc), intervalIntegral.integral_of_le hc,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).1 hii)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
  have := hb.trans hs'.1
  show 0 ≤ 1 / s
  positivity

theorem lintegral_one_div_Ioo {b c : ℝ} (hb : 0 < b) (hc : b ≤ c) :
    ∫⁻ s in Ioo b c, ENNReal.ofReal (1 / s) = ENNReal.ofReal (Real.log (c / b)) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, lintegral_one_div hb hc]

theorem dm_nonneg (ν : Measure E2) (x : E2) (s : ℝ) : 0 ≤ dm ν x s := measureReal_nonneg

theorem dm_mono (ν : Measure E2) [IsFiniteMeasure ν] (x : E2) : Monotone (dm ν x) :=
  fun _ _ h => measureReal_mono (Metric.ball_subset_ball h)

theorem dm_le_univ (ν : Measure E2) [IsFiniteMeasure ν] (x : E2) (s : ℝ) : dm ν x s ≤ ν.real univ :=
  measureReal_mono (subset_univ _)

theorem measurableSet_iso (ν : Measure E2) [IsFiniteMeasure ν] (m₀ d : ℝ) (s₀ : E2 → ℝ) (x : E2) :
    MeasurableSet {s | Iso ν m₀ d s₀ x s} := by
  have hm := (dm_mono ν x).measurable
  refine (measurableSet_lt measurable_const measurable_id).inter ((measurableSet_lt measurable_id measurable_const).inter ?_)
  exact measurableSet_le (hm.comp (measurable_const.mul measurable_id)) ((hm.comp (measurable_id.div_const 4)).add_const _)

theorem measurable_dm (ν : Measure E2) [IsFiniteMeasure ν] : Measurable fun p : E2 × ℝ => dm ν p.1 p.2 := by
  have hS : MeasurableSet {q : (E2 × ℝ) × E2 | dist q.2 q.1.1 < q.1.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

theorem measurableSet_iso_prod (ν : Measure E2) [IsFiniteMeasure ν] (m₀ d : ℝ) {s₀ : E2 → ℝ} (hs : Measurable s₀) :
    MeasurableSet {p : E2 × ℝ | Iso ν m₀ d s₀ p.1 p.2} := by
  have hm := measurable_dm ν
  refine (measurableSet_lt (hs.comp measurable_fst) measurable_snd).inter ((measurableSet_lt measurable_snd measurable_const).inter ?_)
  exact measurableSet_le (hm.comp (measurable_fst.prodMk (measurable_snd.const_mul 4)))
    ((hm.comp (measurable_fst.prodMk (measurable_snd.div_const 4))).add_const _)

/-- The small disk of an isolated scale holds almost `m₀`. -/
theorem Iso.mass_small {ν : Measure E2} [IsFiniteMeasure ν] {m₀ sm d : ℝ} {s₀ : E2 → ℝ} (h : IsScale ν m₀ sm s₀) {x : E2} {s : ℝ}
    (hi : Iso ν m₀ d s₀ x s) : (1 - d) * m₀ < dm ν x (s / 4) := by
  have h0 : 0 < s := (h.sm_pos.trans_le (h.sm_le x)).trans hi.1
  have h1 := h.lt_mass x s hi.1 hi.2.1.le
  have h2 : dm ν x s ≤ dm ν x (4 * s) := dm_mono ν x (by linarith)
  have h3 := hi.2.2
  linarith

theorem integrable_log_scale {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) {ν : Measure E2} {m₀ sm : ℝ} {s₀ : E2 → ℝ}
    (hs : IsScale ν m₀ sm s₀) : Integrable fun x => ρ x * Real.log (1 / s₀ x) := by
  have hpos : ∀ x, 0 < s₀ x := fun x => hs.sm_pos.trans_le (hs.sm_le x)
  have hmeas : Measurable fun x => Real.log (1 / s₀ x) := Real.measurable_log.comp (hs.lip.continuous.measurable.const_div 1)
  refine (hρ.mul_const (Real.log (1 / sm))).mono' (hρ.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ Real.log (1 / s₀ x) := Real.log_nonneg (by rw [le_div_iff₀ (hpos x)]; simpa using hs.le_one x)
  rw [Real.norm_of_nonneg (mul_nonneg (hρ₀ x) h0)]
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by have := hpos x; positivity) ?_) (hρ₀ x)
  exact one_div_le_one_div_of_le hs.sm_pos (hs.sm_le x)

theorem integrable_pressure {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) (hth : Integrable fun x => ρ x * Real.log (ρ x))
    {ν : Measure E2} {m₀ sm : ℝ} (hm₀ : 0 < m₀) {s₀ : E2 → ℝ} (hs : IsScale ν m₀ sm s₀) :
    AEMeasurable (fun x => Real.posLog (ρ x * s₀ x ^ 2 / m₀)) volume ∧
      Integrable fun x => ρ x * Real.posLog (ρ x * s₀ x ^ 2 / m₀) := by
  have hpos : ∀ x, 0 < s₀ x := fun x => hs.sm_pos.trans_le (hs.sm_le x)
  have hmeas : AEMeasurable (fun x => Real.posLog (ρ x * s₀ x ^ 2 / m₀)) volume := by
    have h1 : Measurable Real.posLog := by unfold Real.posLog; fun_prop
    exact h1.comp_aemeasurable ((hρ.aestronglyMeasurable.aemeasurable.mul (hs.lip.continuous.measurable.pow_const 2).aemeasurable).div_const _)
  refine ⟨hmeas, (hth.abs.add (hρ.mul_const |Real.log m₀|)).mono' (hρ.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (hρ₀ x) Real.posLog_nonneg)]
  rcases (hρ₀ x).eq_or_lt with h0 | h0
  · simp [← h0]
  simp only [Pi.add_apply]
  rw [abs_mul, abs_of_pos h0, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h0.le
  refine max_le (by positivity) ?_
  have hx := hpos x
  rw [Real.log_div (by positivity) hm₀.ne', Real.log_mul h0.ne' (by positivity), Real.log_pow]
  have h2 : Real.log (s₀ x) ≤ 0 := Real.log_nonpos hx.le (hs.le_one x)
  have h3 := le_abs_self (Real.log (ρ x))
  have h4 := neg_le_abs (Real.log m₀)
  push_cast
  linarith

/-- Gravity in terms of the measure of the gas: only the distances below 1 make the energy smaller. -/
theorem grav_lower {ρ : E2 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    (hgr : Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume)) :
    -(∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)) ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.posLog (1 / ‖x - y‖)) ∂(massMeasure ρ) ∂(massMeasure ρ)).toReal := by
  have hm : Measurable fun p : E2 × E2 => ENNReal.ofReal (Real.posLog (1 / ‖p.1 - p.2‖)) := by
    unfold Real.posLog; fun_prop
  have hle : ∀ p : E2 × E2, ρ p.1 * ρ p.2 * Real.posLog (1 / ‖p.1 - p.2‖) ≤ |ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖| := by
    intro p
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hρ₀ _) (hρ₀ _))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hρ₀ _) (hρ₀ _))
    rw [Real.posLog, one_div, Real.log_inv]
    exact max_le (abs_nonneg _) (neg_le_abs _)
  have hae : AEStronglyMeasurable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.posLog (1 / ‖p.1 - p.2‖)) (volume.prod volume) := by
    refine (hρ.aestronglyMeasurable.comp_fst.mul hρ.aestronglyMeasurable.comp_snd).mul ?_
    refine Measurable.aestronglyMeasurable ?_
    unfold Real.posLog; fun_prop
  have hi : Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.posLog (1 / ‖p.1 - p.2‖)) (volume.prod volume) := by
    refine hgr.abs.mono' hae (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hρ₀ _) (hρ₀ _)) Real.posLog_nonneg)]
    exact hle p
  have h1 : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.posLog (1 / ‖x - y‖)) ∂(massMeasure ρ) ∂(massMeasure ρ) =
      ∫⁻ p : E2 × E2, ENNReal.ofReal (ρ p.1 * ρ p.2 * Real.posLog (1 / ‖p.1 - p.2‖)) ∂(volume.prod volume) := by
    rw [lintegral_prod _ hae.aemeasurable.ennreal_ofReal]
    have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.posLog (1 / ‖x - y‖)) ∂(massMeasure ρ) =
        ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (Real.posLog (1 / ‖x - y‖)) := fun x => by
      exact lintegral_mass_mul hρ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have := massMeasure_finite hρ₀ hρ
    have hmi : Measurable fun x => ∫⁻ y, ENNReal.ofReal (Real.posLog (1 / ‖x - y‖)) ∂(massMeasure ρ) := hm.lintegral_prod_right'
    rw [lintegral_mass_mul hρ hmi.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [hin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (hρ₀ _) (hρ₀ _)), ENNReal.ofReal_mul (hρ₀ _), mul_assoc]
  rw [h1, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p => mul_nonneg (mul_nonneg (hρ₀ _) (hρ₀ _)) Real.posLog_nonneg) hae, ← integral_neg]
  refine integral_mono hgr.neg hi fun p => ?_
  show -(ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖) ≤ ρ p.1 * ρ p.2 * Real.posLog (1 / ‖p.1 - p.2‖)
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hρ₀ _) (hρ₀ _))
  rw [Real.posLog, one_div, Real.log_inv]
  exact le_max_right _ _

end FilA

end MagneticThreshold

end
