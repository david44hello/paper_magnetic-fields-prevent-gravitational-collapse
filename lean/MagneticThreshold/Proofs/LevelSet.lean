/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Energy
public import MagneticThreshold.Proofs.PolyaSzego

/-! # The size of the region above a level of the potential -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma norm_ez : ‖ez‖ = 1 := by
  rw [ez, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Pi.single_apply]

private lemma volume_ball_e3 {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : E3) r) = ENNReal.ofReal (4 / 3 * Real.pi * r ^ 3) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
    have h1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [h1, h2, Real.Gamma_one_half_eq]
    ring
  have hpi₁ : √Real.pi ^ 3 = Real.pi * √Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  have hpi₂ : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    have : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
    rw [this, Real.rpow_add Real.pi_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hfrac : Real.pi * √Real.pi / (3 / 4 * √Real.pi) = 4 / 3 * Real.pi := by
    field_simp <;> ring
  simp only [Nat.cast_ofNat, hG, hpi₁, hpi₂, hfrac, ← ENNReal.ofReal_pow hr]
  first
  | rw [← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  | rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma hasFDerivAt_norm_e3 {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hδ : 0 < c * ‖x‖ / 2 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E3) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have h1 : (‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • innerSL ℝ x) h) * ((‖x + h‖ + ‖x‖) * ‖x‖) =
      ‖h‖ ^ 2 * ‖x‖ - (‖x + h‖ - ‖x‖) * ⟪x, h⟫ := by
    have hsq : ‖x + h‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪x, h⟫ + ‖h‖ ^ 2 := by
      linarith [norm_add_sq_real x h]
    have hix : innerSL ℝ x h = ⟪x, h⟫ := by simp
    rw [ContinuousLinearMap.smul_apply, hix, smul_eq_mul]
    have hne : ‖x‖ ≠ 0 := hx_pos.ne'
    calc (‖x + h‖ - ‖x‖ - ‖x‖⁻¹ * ⟪x, h⟫) * ((‖x + h‖ + ‖x‖) * ‖x‖)
        = (‖x + h‖ ^ 2 - ‖x‖ ^ 2) * ‖x‖ - (‖x + h‖ + ‖x‖) * (‖x‖⁻¹ * ‖x‖) * ⟪x, h⟫ := by ring
      _ = (2 * ⟪x, h⟫ + ‖h‖ ^ 2) * ‖x‖ - (‖x + h‖ + ‖x‖) * 1 * ⟪x, h⟫ := by
          rw [hsq, inv_mul_cancel₀ hne]
      _ = ‖h‖ ^ 2 * ‖x‖ - (‖x + h‖ - ‖x‖) * ⟪x, h⟫ := by ring
  have hden_pos : 0 < (‖x + h‖ + ‖x‖) * ‖x‖ := by positivity
  have hden_ge : ‖x‖ ^ 2 ≤ (‖x + h‖ + ‖x‖) * ‖x‖ := by
    nlinarith [norm_nonneg (x + h)]
  have hnum : |‖h‖ ^ 2 * ‖x‖ - (‖x + h‖ - ‖x‖) * ⟪x, h⟫| ≤ 2 * ‖x‖ * ‖h‖ ^ 2 := by
    have habs1 : |‖x + h‖ - ‖x‖| ≤ ‖h‖ := by
      simpa using abs_norm_sub_norm_le (x + h) x
    have habs2 : |⟪x, h⟫| ≤ ‖x‖ * ‖h‖ := abs_real_inner_le_norm x h
    calc |‖h‖ ^ 2 * ‖x‖ - (‖x + h‖ - ‖x‖) * ⟪x, h⟫|
        ≤ |‖h‖ ^ 2 * ‖x‖| + |(‖x + h‖ - ‖x‖) * ⟪x, h⟫| := abs_sub _ _
      _ = ‖h‖ ^ 2 * ‖x‖ + |‖x + h‖ - ‖x‖| * |⟪x, h⟫| := by
          rw [abs_of_nonneg (by positivity), abs_mul]
      _ ≤ ‖h‖ ^ 2 * ‖x‖ + ‖h‖ * (‖x‖ * ‖h‖) := by gcongr
      _ = 2 * ‖x‖ * ‖h‖ ^ 2 := by ring
  rw [Real.norm_eq_abs]
  have hdiv : |‖x + h‖ - ‖x‖ - (‖x‖⁻¹ • innerSL ℝ x) h| =
      |‖h‖ ^ 2 * ‖x‖ - (‖x + h‖ - ‖x‖) * ⟪x, h⟫| / ((‖x + h‖ + ‖x‖) * ‖x‖) := by
    rw [← abs_of_pos hden_pos, ← abs_div, ← h1, mul_div_cancel_right₀ _ hden_pos.ne']
  rw [hdiv]
  calc |‖h‖ ^ 2 * ‖x‖ - (‖x + h‖ - ‖x‖) * ⟪x, h⟫| / ((‖x + h‖ + ‖x‖) * ‖x‖)
      ≤ (2 * ‖x‖ * ‖h‖ ^ 2) / ((‖x + h‖ + ‖x‖) * ‖x‖) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ (2 * ‖x‖ * ‖h‖ ^ 2) / (‖x‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = (2 / ‖x‖) * ‖h‖ * ‖h‖ := by
        have hne : ‖x‖ ≠ 0 := hx_pos.ne'
        field_simp
    _ ≤ c * ‖h‖ := by
        have hle : (2 / ‖x‖) * ‖h‖ ≤ c := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hx_pos]
          linarith
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg h)

private lemma norm_fderiv_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) (x : E) :
    ‖fderiv ℝ g x‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ g x
  · refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v => ?_
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 :=
      hd'.comp_hasDerivAt 0 hline
    have h2 : Tendsto (fun t : ℝ => t⁻¹ • (g (x + t • v) - g x)) (𝓝[≠] 0) (𝓝 (fderiv ℝ g x v)) := by
      simpa [zero_add, zero_smul, add_zero] using hasDerivAt_iff_tendsto_slope_zero.mp h1
    have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat ?_
      exact Eventually.of_forall fun n => ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    have h3 : Tendsto (fun n : ℕ => ‖(1 / ((n : ℝ) + 1))⁻¹ • (g (x + (1 / ((n : ℝ) + 1)) • v) - g x)‖)
        atTop (𝓝 ‖fderiv ℝ g x v‖) := (h2.comp hseq).norm
    refine le_of_tendsto h3 (Eventually.of_forall fun n => ?_)
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), ← dist_eq_norm]
    calc (1 / ((n : ℝ) + 1))⁻¹ * dist (g (x + (1 / ((n : ℝ) + 1)) • v)) (g x)
        ≤ (1 / ((n : ℝ) + 1))⁻¹ * (K * dist (x + (1 / ((n : ℝ) + 1)) • v) x) :=
          mul_le_mul_of_nonneg_left (hg.dist_le_mul _ _) (inv_pos.mpr hn).le
      _ = (K : ℝ) * ‖v‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hn]
          have hne : (1 / ((n : ℝ) + 1)) ≠ 0 := hn.ne'
          field_simp
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact K.coe_nonneg

private lemma measurable_deriv_real (f : ℝ → ℝ) : Measurable (deriv f) := by
  change Measurable (fun t => fderiv ℝ f t 1)
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.measurable.comp (measurable_fderiv ℝ f)

private lemma integrable_sq_fderiv_of_lipschitz_compactSupport {g : E3 → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (hs : HasCompactSupport g) :
    Integrable (fun x : E3 => ‖fderiv ℝ g x‖ ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := hs.isBounded.subset_closedBall (0 : E3)
  have hmeas : AEStronglyMeasurable (fun x : E3 => ‖fderiv ℝ g x‖ ^ 2) volume :=
    ((measurable_fderiv ℝ g).norm.pow_const 2).aestronglyMeasurable
  have hint_ind : Integrable ((Metric.closedBall (0 : E3) R₀).indicator (fun _ => (K : ℝ) ^ 2)) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E3) R₀)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact integrable_const _
  refine hint_ind.mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ Metric.closedBall (0 : E3) R₀
  · simp only [indicator_of_mem hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz hg x) 2
  · have hnot : x ∉ tsupport g := fun h => hx (hR₀ h)
    have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport g hne)
    simp [hx, hev.fderiv_eq]

private lemma norm_gradient_eq_norm_fderiv (φ : E3 → ℝ) (x : E3) :
    ‖gradient φ x‖ = ‖fderiv ℝ φ x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma hasCompactSupport_fderiv_e3 {φ : E3 → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (fderiv ℝ φ) := by
  have hsub : tsupport (fderiv ℝ φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport φ hne)
    exact hx (by rw [hev.fderiv_eq]; simp)
  exact hs.of_isClosed_subset (isClosed_tsupport _) hsub

private lemma norm_fderiv_max_zero_le {φ : E3 → ℝ} (hφ : Continuous φ) (x : E3) :
    ‖fderiv ℝ (fun y => max (φ y) 0) x‖ ≤ ‖fderiv ℝ φ x‖ := by
  rcases lt_trichotomy (φ x) 0 with hlt | heq | hgt
  · have hev : (fun y => max (φ y) 0) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt hφ continuous_const).mem_nhds hlt] with y hy
      exact max_eq_right hy.le
    rw [hev.fderiv_eq]
    simp
  · have hmin : IsLocalMin (fun y => max (φ y) 0) x := by
      refine Eventually.of_forall fun y => ?_
      simp [heq]
    rw [hmin.fderiv_eq_zero, norm_zero]
    exact norm_nonneg _
  · have hev : (fun y => max (φ y) 0) =ᶠ[𝓝 x] φ := by
      filter_upwards [(isOpen_lt continuous_const hφ).mem_nhds hgt] with y hy
      exact max_eq_left hy.le
    rw [hev.fderiv_eq]

private lemma ofReal_norm_eq_enorm' {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  first
  | simp
  | (rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]; rfl)

private lemma eLpNorm_two_sq_eq_integral {F : E3 → E3} (hF_meas : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => ‖F x‖ ^ 2)) :
    (eLpNorm F 2 volume).toReal ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
  have h1 : eLpNorm F 2 volume = (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    have hne0 : (2 : ℝ≥0∞) ≠ 0 := by simp
    have hnet : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    simp only [eLpNorm, eLpNorm', hne0, hnet, ite_false, hF_meas, ite_true, ENNReal.toReal_ofNat]
    congr 1
    refine lintegral_congr fun x => ?_
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm']
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private lemma volume_ge_le_eLpNorm_six {g : E3 → ℝ} (hg : AEStronglyMeasurable g volume)
    {δ : ℝ} (hδ : 0 < δ) :
    volume {x | δ ≤ ‖g x‖} ≤ (eLpNorm g 6 volume) ^ 6 / (ENNReal.ofReal δ) ^ 6 := by
  have ha_ne0 : (ENNReal.ofReal δ) ^ 6 ≠ 0 := pow_ne_zero 6 (ENNReal.ofReal_pos.mpr hδ).ne'
  have ha_ne_top : (ENNReal.ofReal δ) ^ 6 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl ha_ne0) (Or.inl ha_ne_top), mul_comm]
  have hsub : {x | δ ≤ ‖g x‖} ⊆ {x | (ENNReal.ofReal δ) ^ 6 ≤ ‖g x‖ₑ ^ 6} := by
    intro x hx
    simp only [mem_setOf_eq] at hx ⊢
    have h1 : ENNReal.ofReal δ ≤ ‖g x‖ₑ := by
      calc ENNReal.ofReal δ ≤ ENNReal.ofReal ‖g x‖ := ENNReal.ofReal_le_ofReal hx
        _ = ‖g x‖ₑ := ofReal_norm_eq_enorm' (g x)
    exact pow_le_pow_left' h1 6
  have hmarkov : (ENNReal.ofReal δ) ^ 6 * volume {x | (ENNReal.ofReal δ) ^ 6 ≤ ‖g x‖ₑ ^ 6} ≤
      ∫⁻ x, ‖g x‖ₑ ^ 6 :=
    mul_meas_ge_le_lintegral₀ (hg.enorm.pow_const 6) ((ENNReal.ofReal δ) ^ 6)
  have hnorm : ∫⁻ x, ‖g x‖ₑ ^ 6 = (eLpNorm g 6 volume) ^ 6 := by
    have hne0 : (6 : ℝ≥0∞) ≠ 0 := by simp
    have hnet : (6 : ℝ≥0∞) ≠ ⊤ := by simp
    simp only [eLpNorm, eLpNorm', hne0, hnet, ite_false, hg, ite_true, ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / (6 : ℝ)) * ((6 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  calc (ENNReal.ofReal δ) ^ 6 * volume {x | δ ≤ ‖g x‖}
      ≤ (ENNReal.ofReal δ) ^ 6 * volume {x | (ENNReal.ofReal δ) ^ 6 ≤ ‖g x‖ₑ ^ 6} :=
        mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
    _ ≤ ∫⁻ x, ‖g x‖ₑ ^ 6 := hmarkov
    _ = (eLpNorm g 6 volume) ^ 6 := hnorm

private lemma radial_deriv_le {σ : E3 → ℝ} {f : ℝ → ℝ} (hσ_eq : ∀ x : E3, σ x = f ‖x‖)
    {x : E3} (hx : x ≠ 0) :
    |deriv f ‖x‖| ≤ ‖fderiv ℝ σ x‖ := by
  by_cases hdf : DifferentiableAt ℝ f ‖x‖
  · have hdσ : DifferentiableAt ℝ σ x := by
      have : σ = f ∘ fun y : E3 => ‖y‖ := funext hσ_eq
      rw [this]
      exact DifferentiableAt.comp x hdf (hasFDerivAt_norm_e3 hx).differentiableAt
    let u : E3 := ‖x‖⁻¹ • x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    let γ : ℝ → E3 := fun t => t • u
    have hγ : HasDerivAt γ u ‖x‖ := by
      simpa [γ] using (hasDerivAt_id ‖x‖).smul_const u
    have hγx : γ ‖x‖ = x := by
      simp [γ, u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
    have hdσ' : HasFDerivAt σ (fderiv ℝ σ x) (γ ‖x‖) := by
      rw [hγx]
      exact hdσ.hasFDerivAt
    have hcomp : HasDerivAt (σ ∘ γ) (fderiv ℝ σ x u) ‖x‖ :=
      hdσ'.comp_hasDerivAt ‖x‖ hγ
    have hev : f =ᶠ[𝓝 ‖x‖] (σ ∘ γ) := by
      filter_upwards [Ioi_mem_nhds hx_pos] with t ht
      simp only [Function.comp_apply, γ, hσ_eq, norm_smul, hu_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos ht]
    have hfd : HasDerivAt f (fderiv ℝ σ x u) ‖x‖ :=
      hcomp.congr_of_eventuallyEq hev
    rw [hfd.deriv, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ σ x u‖ ≤ ‖fderiv ℝ σ x‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ σ x‖ := by rw [hu_norm, mul_one]
  · rw [deriv_zero_of_not_differentiableAt hdf, abs_zero]
    exact norm_nonneg _

private lemma radial_1d_cauchy_schwarz {f : ℝ → ℝ} {K : ℝ≥0} (hf_lip : LipschitzWith K f)
    {r R : ℝ} (hr_pos : 0 < r) (hrR_lt : r < R) (hfR : f R = 0) :
    (f r) ^ 2 * r ≤ ∫ t in r..R, t ^ 2 * (deriv f t) ^ 2 := by
  have hrR : r ≤ R := hrR_lt.le
  have hR_pos : 0 < R := lt_trans hr_pos hrR_lt
  have hAC : AbsolutelyContinuousOnInterval f r R :=
    hf_lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hftc : ∫ t in r..R, deriv f t = -f r := by
    rw [hAC.integral_deriv_eq_sub, hfR, zero_sub]
  have hderiv_bound : ∀ t : ℝ, ‖deriv f t‖ ≤ K := by
    intro t
    change ‖fderiv ℝ f t 1‖ ≤ K
    calc ‖fderiv ℝ f t 1‖ ≤ ‖fderiv ℝ f t‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f t‖ := by simp
      _ ≤ K := norm_fderiv_le_of_lipschitz hf_lip t
  haveI : IsFiniteMeasure (volume.restrict (Ioc r R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint_deriv : IntervalIntegrable (deriv f) volume r R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrR]
    exact (integrable_const (K : ℝ)).mono' (measurable_deriv_real f).aestronglyMeasurable
      (Eventually.of_forall hderiv_bound)
  have hint_sq : IntervalIntegrable (fun t => t ^ 2 * (deriv f t) ^ 2) volume r R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrR]
    refine (integrable_const (R ^ 2 * (K : ℝ) ^ 2)).mono'
      ((measurable_id.pow_const 2).mul ((measurable_deriv_real f).pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    have ht_pos : 0 < t := lt_trans hr_pos ht.1
    have ht_sq : t ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ht_pos.le ht.2 2
    have hd_sq : (deriv f t) ^ 2 ≤ (K : ℝ) ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (hderiv_bound t) 2
    exact mul_le_mul ht_sq hd_sq (sq_nonneg _) (sq_nonneg _)
  have hint_inv : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume r R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_id.pow 2).inv₀ fun t ht => ?_
    rw [uIcc_of_le hrR] at ht
    exact pow_ne_zero 2 (lt_of_lt_of_le hr_pos ht.1).ne'
  have hB_eq : ∫ t in r..R, (t ^ 2)⁻¹ = r⁻¹ - R⁻¹ := by
    have hderiv : ∀ t ∈ uIcc r R, HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := fun t ht => by
      rw [uIcc_of_le hrR] at ht
      exact hasDerivAt_inv (lt_of_lt_of_le hr_pos ht.1).ne'
    have hneg : ∫ t in r..R, -(t ^ 2)⁻¹ = R⁻¹ - r⁻¹ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv.neg
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  set A : ℝ := ∫ t in r..R, t ^ 2 * (deriv f t) ^ 2
  set C : ℝ := ∫ t in r..R, deriv f t
  set B : ℝ := r⁻¹ - R⁻¹
  have hB_pos : 0 < B := sub_pos.mpr ((inv_lt_inv₀ hR_pos hr_pos).mpr hrR_lt)
  set μ : ℝ := C / B
  have hcs_nonneg : 0 ≤ ∫ t in r..R, (t * deriv f t - μ * t⁻¹) ^ 2 :=
    intervalIntegral.integral_nonneg hrR fun _ _ => sq_nonneg _
  have hcs_eq : ∫ t in r..R, (t * deriv f t - μ * t⁻¹) ^ 2 = A - 2 * μ * C + μ ^ 2 * B := by
    have hcongr : ∫ t in r..R, (t * deriv f t - μ * t⁻¹) ^ 2 =
        ∫ t in r..R, ((t ^ 2 * (deriv f t) ^ 2 - (2 * μ) * deriv f t) + μ ^ 2 * (t ^ 2)⁻¹) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hrR] at ht
      have ht_ne : t ≠ 0 := (lt_of_lt_of_le hr_pos ht.1).ne'
      field_simp <;> ring
    rw [hcongr,
      intervalIntegral.integral_add (hint_sq.sub (hint_deriv.const_mul _)) (hint_inv.const_mul _),
      intervalIntegral.integral_sub hint_sq (hint_deriv.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hB_eq]
  have hC_sq : C ^ 2 ≤ A * B := by
    have h0 : 0 ≤ A - 2 * μ * C + μ ^ 2 * B := hcs_eq ▸ hcs_nonneg
    have h1 : A - 2 * μ * C + μ ^ 2 * B = A - C ^ 2 / B := by
      dsimp [μ]
      have hB_ne : B ≠ 0 := hB_pos.ne'
      field_simp <;> ring
    rw [h1, sub_nonneg, div_le_iff₀ hB_pos] at h0
    exact h0
  have hA_nonneg : 0 ≤ A :=
    intervalIntegral.integral_nonneg hrR fun _ _ => by positivity
  have hB_le : B ≤ r⁻¹ := by
    dsimp [B]
    linarith [inv_pos.mpr hR_pos]
  have hC_sq_eq : (f r) ^ 2 = C ^ 2 := by
    have hC_eq : C = -f r := hftc
    rw [hC_eq, neg_sq]
  rw [hC_sq_eq]
  have h1 : C ^ 2 ≤ A * r⁻¹ := hC_sq.trans (mul_le_mul_of_nonneg_left hB_le hA_nonneg)
  calc C ^ 2 * r ≤ (A * r⁻¹) * r := mul_le_mul_of_nonneg_right h1 hr_pos.le
    _ = A := by rw [mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one]

/-- A radially decreasing Lipschitz function with compact support that is at least `s` on a ball of radius `r` has `∫ |∇σ|² ≥ 4 π s² r`. -/
theorem radial_energy_lower {σ : E3 → ℝ} (hσ : ∃ K : ℝ≥0, LipschitzWith K σ) (hs : HasCompactSupport σ)
    (hdec : ∀ x y, ‖x‖ ≤ ‖y‖ → σ y ≤ σ x) {s r : ℝ} (hs₀ : 0 ≤ s) (hr : 0 ≤ r) (hball : ∀ x, ‖x‖ < r → s ≤ σ x) :
    4 * Real.pi * s ^ 2 * r ≤ ∫ x, ‖fderiv ℝ σ x‖ ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [mul_zero]
    exact integral_nonneg fun _ => sq_nonneg _
  rcases hs₀.eq_or_lt with rfl | hs_pos
  · have hz : 4 * Real.pi * (0 : ℝ) ^ 2 * r = 0 := by ring
    rw [hz]
    exact integral_nonneg fun _ => sq_nonneg _
  obtain ⟨K, hK⟩ := hσ
  let f : ℝ → ℝ := fun t => σ (t • ez)
  have hσ_eq : ∀ x : E3, σ x = f ‖x‖ := by
    intro x
    have hnorm : ‖‖x‖ • ez‖ = ‖x‖ := by
      rw [norm_smul, norm_ez, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    exact le_antisymm (hdec (‖x‖ • ez) x hnorm.le) (hdec x (‖x‖ • ez) hnorm.ge)
  have hf_lip : LipschitzWith K f := by
    have hline : LipschitzWith 1 (fun t : ℝ => t • ez) := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, ← sub_smul, norm_smul, norm_ez, mul_one,
        Real.norm_eq_abs, Real.dist_eq]
    simpa [f, Function.comp_def] using hK.comp hline
  have hfr : s ≤ f r := by
    let u : ℕ → ℝ := fun n => (1 - 1 / ((n : ℝ) + 2)) * r
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := h1.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
    have hu_tendsto : Tendsto u atTop (𝓝 r) := by
      simpa [u] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const r
    refine ge_of_tendsto (hf_lip.continuous.continuousAt.tendsto.comp hu_tendsto)
      (Eventually.of_forall fun n => ?_)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hu_pos : 0 < u n := mul_pos (sub_pos.mpr hfrac_lt) hr_pos
    have hu_lt : u n < r := by
      dsimp [u]
      nlinarith
    have hnorm_u : ‖u n • ez‖ < r := by
      rw [norm_smul, norm_ez, mul_one, Real.norm_eq_abs, abs_of_pos hu_pos]
      exact hu_lt
    exact hball (u n • ez) hnorm_u
  obtain ⟨R₀, hR₀⟩ := hs.isBounded.subset_closedBall (0 : E3)
  set R : ℝ := max (r + 1) (R₀ + 1)
  have hrR_lt : r < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hrR : r ≤ R := hrR_lt.le
  have hR_pos : 0 < R := lt_trans hr_pos hrR_lt
  have hfR : f R = 0 := by
    by_contra hne
    have hle := hR₀ (subset_tsupport σ hne)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_ez, mul_one,
      Real.norm_eq_abs, abs_of_pos hR_pos] at hle
    have hR_ge : R₀ + 1 ≤ R := le_max_right _ _
    linarith
  have hint_σ : Integrable (fun x : E3 => ‖fderiv ℝ σ x‖ ^ 2) :=
    integrable_sq_fderiv_of_lipschitz_compactSupport hK hs
  let h : ℝ → ℝ := (Ioo r R).indicator (fun t => (deriv f t) ^ 2)
  have hle_pt : ∀ x : E3, h ‖x‖ ≤ ‖fderiv ℝ σ x‖ ^ 2 := by
    intro x
    by_cases hx : ‖x‖ ∈ Ioo r R
    · simp only [h, indicator_of_mem hx]
      have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_trans hr_pos hx.1)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (radial_deriv_le hσ_eq hx0) 2
    · simp [h, hx, sq_nonneg]
  have hint_h : Integrable (fun x : E3 => h ‖x‖) := by
    have hmeas : AEStronglyMeasurable (fun x : E3 => h ‖x‖) volume :=
      (((measurable_deriv_real f).pow_const 2).indicator measurableSet_Ioo |>.comp
        continuous_norm.measurable).aestronglyMeasurable
    refine hint_σ.mono' hmeas (Eventually.of_forall fun x => ?_)
    have hnn : 0 ≤ h ‖x‖ := by
      by_cases hx : ‖x‖ ∈ Ioo r R <;> simp [h, hx, sq_nonneg]
    rw [Real.norm_of_nonneg hnn]
    exact hle_pt x
  have hint_mono : ∫ x : E3, h ‖x‖ ≤ ∫ x : E3, ‖fderiv ℝ σ x‖ ^ 2 :=
    integral_mono hint_h hint_σ hle_pt
  have hpolar : ∫ x : E3, h ‖x‖ = 4 * Real.pi * ∫ t in Ioi (0 : ℝ), t ^ 2 * h t := by
    rw [integral_fun_norm_addHaar]
    have hvol1 : (volume (Metric.ball (0 : E3) 1)).toReal = 4 / 3 * Real.pi := by
      rw [volume_ball_e3 zero_le_one, ENNReal.toReal_ofReal (by positivity)]
      ring
    simp only [Measure.real, finrank_euclideanSpace_fin, hvol1, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub]
    ring
  have h1d : ∫ t in Ioi (0 : ℝ), t ^ 2 * h t = ∫ t in r..R, t ^ 2 * (deriv f t) ^ 2 := by
    have hmul_ind : (fun t : ℝ => t ^ 2 * h t) =
        (Ioo r R).indicator (fun t => t ^ 2 * (deriv f t) ^ 2) := by
      ext t
      by_cases ht : t ∈ Ioo r R <;> simp [h, ht]
    have hIoo_sub : Ioo r R ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans hr_pos ht.1
    rw [hmul_ind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left hIoo_sub, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hrR]
  have hs_sq_le : s ^ 2 ≤ (f r) ^ 2 := pow_le_pow_left₀ hs_pos.le hfr 2
  have hcs := radial_1d_cauchy_schwarz hf_lip hr_pos hrR_lt hfR
  calc 4 * Real.pi * s ^ 2 * r
      = 4 * Real.pi * (s ^ 2 * r) := by ring
    _ ≤ 4 * Real.pi * ((f r) ^ 2 * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_sq_le hr_pos.le) (by positivity)
    _ ≤ 4 * Real.pi * ∫ t in r..R, t ^ 2 * (deriv f t) ^ 2 :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ∫ x : E3, h ‖x‖ := by rw [hpolar, h1d]
    _ ≤ ∫ x : E3, ‖fderiv ℝ σ x‖ ^ 2 := hint_mono

private lemma lipschitz_max_zero : LipschitzWith 1 (fun y : ℝ => max y 0) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  have h1 : a - b ≤ |a - b| := le_abs_self _
  have h2 : -(a - b) ≤ |a - b| := neg_le_abs _
  have h3 : 0 ≤ |a - b| := abs_nonneg _
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
  · rw [max_eq_left ha, max_eq_left hb]; constructor <;> linarith

private lemma lipschitz_of_isTest {φ : E3 → ℝ} (hφ : IsTest φ) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hfd_supp : HasCompactSupport (fderiv ℝ φ) := hasCompactSupport_fderiv_e3 hφ.2
  obtain ⟨C, hC⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
  refine ⟨Real.toNNReal (max C 0), ?_⟩
  refine lipschitzWith_of_nnnorm_fderiv_le (hφ.1.differentiable (by simp)) fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
  exact (hC x).trans (le_max_left C 0)

private lemma lipschitz_test_max_zero {φ : E3 → ℝ} (hφ : IsTest φ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun x => max (φ x) 0) := by
  obtain ⟨K, hK⟩ := lipschitz_of_isTest hφ
  refine ⟨K, ?_⟩
  simpa [Function.comp_def] using lipschitz_max_zero.comp hK

private lemma integrable_sq_fderiv_of_isTest {φ : E3 → ℝ} (hφ : IsTest φ) :
    Integrable (fun x : E3 => ‖fderiv ℝ φ x‖ ^ 2) := by
  obtain ⟨K, hK⟩ := lipschitz_of_isTest hφ
  exact integrable_sq_fderiv_of_lipschitz_compactSupport hK hφ.2

private lemma rearrangement_decreasing {fn σn : E3 → ℝ} (hrearr : IsRearrangement fn σn)
    (hσ_cont : Continuous σn) : ∀ x y : E3, ‖x‖ ≤ ‖y‖ → σn y ≤ σn x := by
  intro x y hxy
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; exact le_rfl
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let xk : ℕ → E3 := fun k => (1 / ((k : ℝ) + 1)) • y
      have hxk_tendsto : Tendsto xk atTop (𝓝 (0 : E3)) := by
        have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [xk] using h1.smul_const y
      refine ge_of_tendsto (hσ_cont.continuousAt.tendsto.comp hxk_tendsto)
        (Eventually.of_forall fun k => ?_)
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hxk_norm : ‖xk k‖ = 1 / ((k : ℝ) + 1) * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
      exact hrearr.decreasing (xk k) y (by rw [hxk_norm]; positivity)
        (by rw [hxk_norm]; nlinarith)
  · exact hrearr.decreasing x y (norm_pos_iff.mpr hx0) hxy

private lemma rearrangement_hasCompactSupport {fn σn : E3 → ℝ} (hfn_supp : HasCompactSupport fn)
    (hrearr : IsRearrangement fn σn) (hdec : ∀ x y : E3, ‖x‖ ≤ ‖y‖ → σn y ≤ σn x) :
    HasCompactSupport σn := by
  obtain ⟨R₁, hR₁⟩ := hfn_supp.isBounded.subset_closedBall (0 : E3)
  set R₁' : ℝ := max R₁ 0 + 1
  have hR₁'_pos : 0 < R₁' := by positivity
  have hfn_in_ball : ∀ x, 0 < fn x → x ∈ Metric.ball (0 : E3) R₁' := by
    intro x hx
    have hmem := hR₁ (subset_tsupport fn hx.ne')
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    rw [Metric.mem_ball, dist_zero_right]
    linarith [le_max_left R₁ 0]
  set R₂ : ℝ := R₁' + 1
  have hR₂_gt : R₁' < R₂ := by linarith
  have hzero_out : ∀ y : E3, R₂ < ‖y‖ → σn y = 0 := by
    intro y hy
    by_contra hne
    have hpos : 0 < σn y := lt_of_le_of_ne (hrearr.nonneg y) (Ne.symm hne)
    set ε : ℝ := σn y / 2
    have hε : 0 < ε := by positivity
    have hsub : Metric.ball (0 : E3) R₂ ⊆ {x | ε < σn x} := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hle : σn y ≤ σn x := hdec x y (lt_trans hx hy).le
      show ε < σn x
      dsimp [ε]
      linarith
    have hvol_le : volume (Metric.ball (0 : E3) R₂) ≤ volume (Metric.ball (0 : E3) R₁') :=
      calc volume (Metric.ball (0 : E3) R₂)
          ≤ volume {x | ε < σn x} := measure_mono hsub
        _ = volume {x | ε < fn x} := hrearr.volume_eq ε hε
        _ ≤ volume (Metric.ball (0 : E3) R₁') :=
            measure_mono fun x hx => hfn_in_ball x (lt_trans hε hx)
    rw [volume_ball_e3 (by positivity), volume_ball_e3 hR₁'_pos.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
    have hcube : R₂ ^ 3 ≤ R₁' ^ 3 := by nlinarith [Real.pi_pos]
    have hcube_lt : R₁' ^ 3 < R₂ ^ 3 := pow_lt_pow_left₀ hR₂_gt hR₁'_pos.le (by norm_num)
    linarith
  have hsub_supp : tsupport σn ⊆ Metric.closedBall (0 : E3) R₂ := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hy (hzero_out y (not_le.mp hgt))
  exact (isCompact_closedBall (0 : E3) R₂).of_isClosed_subset (isClosed_tsupport σn) hsub_supp

private lemma volume_gt_le_of_test {φ : E3 → ℝ} (hφ : IsTest φ)
    {t : ℝ} (ht : 0 < t) :
    volume {x | t < max (φ x) 0} ≤
      ENNReal.ofReal (4 / 3 * Real.pi * ((∫ x, ‖fderiv ℝ φ x‖ ^ 2) / (4 * Real.pi * t ^ 2)) ^ 3) := by
  let fn : E3 → ℝ := fun x => max (φ x) 0
  have hfn_nonneg : ∀ x, 0 ≤ fn x := fun x => le_max_right _ _
  have hfn_supp : HasCompactSupport fn :=
    hφ.2.comp_left (g := fun y : ℝ => max y 0) (max_self 0)
  obtain ⟨Kf, hKf⟩ := lipschitz_test_max_zero hφ
  obtain ⟨σn, hrearr, ⟨Kσ, hKσ⟩, hσ_energy⟩ := polyaSzego fn ⟨Kf, hKf⟩ hfn_supp hfn_nonneg
  have hdec : ∀ x y : E3, ‖x‖ ≤ ‖y‖ → σn y ≤ σn x :=
    rearrangement_decreasing hrearr hKσ.continuous
  have hσ_supp : HasCompactSupport σn :=
    rearrangement_hasCompactSupport hfn_supp hrearr hdec
  obtain ⟨R₁, hR₁⟩ := hfn_supp.isBounded.subset_closedBall (0 : E3)
  have hvol_lt_top : volume {x | t < fn x} < ⊤ := by
    have hsub : {x | t < fn x} ⊆ Metric.closedBall (0 : E3) R₁ := fun x hx =>
      hR₁ (subset_tsupport fn (lt_trans ht hx).ne')
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  set vn : ℝ := (volume {x | t < fn x}).toReal
  set rn : ℝ := (vn / (4 / 3 * Real.pi)) ^ (1 / 3 : ℝ)
  have hdiv_nn : 0 ≤ vn / (4 / 3 * Real.pi) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hrn_nn : 0 ≤ rn := Real.rpow_nonneg hdiv_nn _
  have hrn_cube : 4 / 3 * Real.pi * rn ^ 3 = vn := by
    have hpow : rn ^ 3 = vn / (4 / 3 * Real.pi) := by
      rw [← Real.rpow_natCast rn 3, ← Real.rpow_mul hdiv_nn,
        show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [hpow]
    exact mul_div_cancel₀ _ (by positivity)
  have hvol_ball_rn : volume (Metric.ball (0 : E3) rn) = volume {x | t < σn x} := by
    rw [volume_ball_e3 hrn_nn, hrn_cube, ENNReal.ofReal_toReal hvol_lt_top.ne,
      hrearr.volume_eq t ht]
  have hball_rn : ∀ x : E3, ‖x‖ < rn → t ≤ σn x := by
    intro x hx
    by_contra hlt
    push_neg at hlt
    have hsub : {y : E3 | t < σn y} ⊆ Metric.ball (0 : E3) ‖x‖ := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      by_contra hge
      have hle := hdec x y (not_lt.mp hge)
      linarith [show t < σn y from hy]
    have hvol_le : volume (Metric.ball (0 : E3) rn) ≤ volume (Metric.ball (0 : E3) ‖x‖) := by
      rw [hvol_ball_rn]
      exact measure_mono hsub
    rw [volume_ball_e3 hrn_nn, volume_ball_e3 (norm_nonneg x),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
    have hcube : rn ^ 3 ≤ ‖x‖ ^ 3 := by nlinarith [Real.pi_pos]
    have hcube_lt : ‖x‖ ^ 3 < rn ^ 3 := pow_lt_pow_left₀ hx (norm_nonneg x) (by norm_num)
    linarith
  have hfn_energy : ∫ x, ‖fderiv ℝ fn x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
    have hint_fn : Integrable (fun x => ‖fderiv ℝ fn x‖ ^ 2) :=
      integrable_sq_fderiv_of_lipschitz_compactSupport hKf hfn_supp
    have hint_φ : Integrable (fun x => ‖fderiv ℝ φ x‖ ^ 2) :=
      integrable_sq_fderiv_of_isTest hφ
    exact integral_mono hint_fn hint_φ fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_max_zero_le hφ.1.continuous x) 2
  have hrad : 4 * Real.pi * t ^ 2 * rn ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 :=
    calc 4 * Real.pi * t ^ 2 * rn
        ≤ ∫ x, ‖fderiv ℝ σn x‖ ^ 2 :=
          radial_energy_lower ⟨Kσ, hKσ⟩ hσ_supp hdec ht.le hrn_nn hball_rn
      _ ≤ ∫ x, ‖fderiv ℝ fn x‖ ^ 2 := hσ_energy
      _ ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := hfn_energy
  have hrn_le : rn ≤ (∫ x, ‖fderiv ℝ φ x‖ ^ 2) / (4 * Real.pi * t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc rn * (4 * Real.pi * t ^ 2) = 4 * Real.pi * t ^ 2 * rn := by ring
      _ ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := hrad
  change volume {x | t < fn x} ≤ _
  rw [← hrearr.volume_eq t ht, ← hvol_ball_rn, volume_ball_e3 hrn_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrn_nn hrn_le 3) (by positivity)

private lemma ennreal_tendsto_pow_six_zero {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => f n ^ 6) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => f n * f n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul hf (Or.inr ENNReal.zero_ne_top) hf (Or.inr ENNReal.zero_ne_top)
  have h3 : Tendsto (fun n => (f n * f n) * f n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul h2 (Or.inr ENNReal.zero_ne_top) hf (Or.inr ENNReal.zero_ne_top)
  have h6 : Tendsto (fun n => ((f n * f n) * f n) * ((f n * f n) * f n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul h3 (Or.inr ENNReal.zero_ne_top) h3 (Or.inr ENNReal.zero_ne_top)
  refine h6.congr fun n => ?_
  ring

private lemma dirichlet_energy_upper_seq {φ : ℕ → E3 → ℝ} {W : E3 → E3}
    (hφ_test : ∀ n, IsTest (φ n))
    (hφ_grad : Tendsto (fun n => eLpNorm (fun x => gradient (φ n) x - W x) 2 volume) atTop (𝓝 0))
    (hW_meas : AEStronglyMeasurable W volume) (hW_Lp : MemLp W 2 volume) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 (∫ x, ‖W x‖ ^ 2)) ∧
      ∀ᶠ n in atTop, ∫ x, ‖fderiv ℝ (φ n) x‖ ^ 2 ≤ E n := by
  have hgrad_cont : ∀ n, Continuous (gradient (φ n)) := fun n =>
    (InnerProductSpace.toDual ℝ E3).symm.continuous.comp ((hφ_test n).1.continuous_fderiv (by simp))
  have hgrad_int : ∀ n, Integrable (fun x => ‖gradient (φ n) x‖ ^ 2) := fun n => by
    simp_rw [norm_gradient_eq_norm_fderiv]
    exact integrable_sq_fderiv_of_isTest (hφ_test n)
  let B : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun x => gradient (φ n) x - W x) 2 volume + eLpNorm W 2 volume
  have hB_tendsto : Tendsto B atTop (𝓝 (eLpNorm W 2 volume)) := by
    simpa [B] using hφ_grad.add (tendsto_const_nhds (x := eLpNorm W 2 volume))
  have hB_lt_top : ∀ᶠ n in atTop, B n < ⊤ :=
    hB_tendsto.eventually (isOpen_Iio.mem_nhds hW_Lp.eLpNorm_lt_top)
  let E : ℕ → ℝ := fun n => (B n).toReal ^ 2
  refine ⟨E, ?_, ?_⟩
  · have h1 := (ENNReal.tendsto_toReal hW_Lp.eLpNorm_lt_top.ne).comp hB_tendsto
    have h2 : Tendsto E atTop (𝓝 ((eLpNorm W 2 volume).toReal ^ 2)) := h1.pow 2
    rwa [eLpNorm_two_sq_eq_integral hW_meas hW_Lp.norm.integrable_sq] at h2
  · filter_upwards [hB_lt_top] with n hBn
    have htri : eLpNorm (gradient (φ n)) 2 volume ≤ B n := by
      have heq : gradient (φ n) = (fun x => gradient (φ n) x - W x) + W :=
        funext fun x => (sub_add_cancel _ _).symm
      rw [heq]
      have h12 : (1 : ℝ≥0∞) ≤ 2 := by
        rw [← one_add_one_eq_two]
        exact le_add_of_nonneg_right zero_le_one
      exact eLpNorm_add_le h12
    have htoReal : (eLpNorm (gradient (φ n)) 2 volume).toReal ≤ (B n).toReal :=
      ENNReal.toReal_mono hBn.ne htri
    calc ∫ x, ‖fderiv ℝ (φ n) x‖ ^ 2
        = ∫ x, ‖gradient (φ n) x‖ ^ 2 := by simp_rw [← norm_gradient_eq_norm_fderiv]
      _ = (eLpNorm (gradient (φ n)) 2 volume).toReal ^ 2 :=
          (eLpNorm_two_sq_eq_integral (hgrad_cont n).aestronglyMeasurable (hgrad_int n)).symm
      _ ≤ E n := pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2

private lemma levelSet_volume_le_of_dirichlet {u : E3 → ℝ} {W : E3 → E3}
    {c E0 s : ℝ} (hc : 0 < c) (hs0 : 0 < s) (hs1 : s < 1)
    (hw_meas : AEStronglyMeasurable (fun x => min (u x) c) volume)
    (hW_meas : AEStronglyMeasurable W volume)
    (hw_grad : HasDirichletGrad (fun x => min (u x) c) W)
    (hW_energy : ∫ x, ‖W x‖ ^ 2 ≤ E0) :
    volume {x | c ≤ u x} ≤ ENNReal.ofReal (4 / 3 * Real.pi * (E0 / (4 * Real.pi * (s * c) ^ 2)) ^ 3) := by
  let w : E3 → ℝ := fun x => min (u x) c
  have hW_Lp : MemLp W 2 volume := (hw_grad.memLp hw_meas hW_meas).2
  obtain ⟨φ, hφ_test, hφ_L6, hφ_grad⟩ := hw_grad
  obtain ⟨E, hE_tendsto, hφ_energy_le⟩ :=
    dirichlet_energy_upper_seq hφ_test hφ_grad hW_meas hW_Lp
  set t : ℝ := s * c
  set δ : ℝ := (1 - s) * c
  have ht : 0 < t := mul_pos hs0 hc
  have hδ : 0 < δ := mul_pos (sub_pos.mpr hs1) hc
  have hbound_n : ∀ᶠ n in atTop,
      volume {x | c ≤ u x} ≤
        ENNReal.ofReal (4 / 3 * Real.pi * (E n / (4 * Real.pi * t ^ 2)) ^ 3) +
          (eLpNorm (fun x => φ n x - w x) 6 volume) ^ 6 / (ENNReal.ofReal δ) ^ 6 := by
    filter_upwards [hφ_energy_le] with n hEn
    have hvol_fn_le : volume {x | t < max (φ n x) 0} ≤
        ENNReal.ofReal (4 / 3 * Real.pi * (E n / (4 * Real.pi * t ^ 2)) ^ 3) := by
      refine (volume_gt_le_of_test (hφ_test n) ht).trans (ENNReal.ofReal_le_ofReal ?_)
      have hint_nn : 0 ≤ (∫ x, ‖fderiv ℝ (φ n) x‖ ^ 2) / (4 * Real.pi * t ^ 2) :=
        div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      have hdiv_le : (∫ x, ‖fderiv ℝ (φ n) x‖ ^ 2) / (4 * Real.pi * t ^ 2) ≤
          E n / (4 * Real.pi * t ^ 2) :=
        div_le_div_of_nonneg_right hEn (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hint_nn hdiv_le 3) (by positivity)
    have hcover : {x | c ≤ u x} ⊆ {x | t < max (φ n x) 0} ∪ {x | δ ≤ ‖φ n x - w x‖} := by
      intro x hx
      by_cases htx : t < max (φ n x) 0
      · exact Or.inl htx
      · right
        have hφ_le : φ n x ≤ t := (le_max_left _ _).trans (not_lt.mp htx)
        have hw_eq : w x = c := min_eq_right hx
        rw [mem_setOf_eq, Real.norm_eq_abs, hw_eq]
        calc δ = c - t := by dsimp [δ, t]; ring
          _ ≤ c - φ n x := by linarith
          _ = -(φ n x - c) := by ring
          _ ≤ |φ n x - c| := neg_le_abs _
    have hdiff_meas : AEStronglyMeasurable (fun x => φ n x - w x) volume :=
      (hφ_test n).1.continuous.aestronglyMeasurable.sub hw_meas
    calc volume {x | c ≤ u x}
        ≤ volume ({x | t < max (φ n x) 0} ∪ {x | δ ≤ ‖φ n x - w x‖}) := measure_mono hcover
      _ ≤ volume {x | t < max (φ n x) 0} + volume {x | δ ≤ ‖φ n x - w x‖} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (4 / 3 * Real.pi * (E n / (4 * Real.pi * t ^ 2)) ^ 3) +
            (eLpNorm (fun x => φ n x - w x) 6 volume) ^ 6 / (ENNReal.ofReal δ) ^ 6 :=
          add_le_add hvol_fn_le (volume_ge_le_eLpNorm_six hdiff_meas hδ)
  have hlim_rhs : Tendsto (fun n =>
      ENNReal.ofReal (4 / 3 * Real.pi * (E n / (4 * Real.pi * t ^ 2)) ^ 3) +
        (eLpNorm (fun x => φ n x - w x) 6 volume) ^ 6 / (ENNReal.ofReal δ) ^ 6)
      atTop (𝓝 (ENNReal.ofReal (4 / 3 * Real.pi * ((∫ x, ‖W x‖ ^ 2) / (4 * Real.pi * t ^ 2)) ^ 3))) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (4 / 3 * Real.pi * (E n / (4 * Real.pi * t ^ 2)) ^ 3))
        atTop (𝓝 (ENNReal.ofReal (4 / 3 * Real.pi * ((∫ x, ‖W x‖ ^ 2) / (4 * Real.pi * t ^ 2)) ^ 3))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hE_tendsto.div_const (4 * Real.pi * t ^ 2)).pow 3).const_mul (4 / 3 * Real.pi))
    have h2 : Tendsto (fun n => (eLpNorm (fun x => φ n x - w x) 6 volume) ^ 6 / (ENNReal.ofReal δ) ^ 6)
        atTop (𝓝 0) := by
      have hδ_ne0 : (ENNReal.ofReal δ) ^ 6 ≠ 0 := pow_ne_zero 6 (ENNReal.ofReal_pos.mpr hδ).ne'
      have hpow6 := ennreal_tendsto_pow_six_zero hφ_L6
      have hinv_ne : ((ENNReal.ofReal δ) ^ 6)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hδ_ne0
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul hpow6 (Or.inr hinv_ne)
        (tendsto_const_nhds (x := ((ENNReal.ofReal δ) ^ 6)⁻¹)) (Or.inr ENNReal.zero_ne_top)
    simpa using h1.add h2
  have hlim_le : volume {x | c ≤ u x} ≤
      ENNReal.ofReal (4 / 3 * Real.pi * ((∫ x, ‖W x‖ ^ 2) / (4 * Real.pi * t ^ 2)) ^ 3) :=
    ge_of_tendsto hlim_rhs hbound_n
  refine hlim_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hfrac_le : (∫ x, ‖W x‖ ^ 2) / (4 * Real.pi * t ^ 2) ≤ E0 / (4 * Real.pi * t ^ 2) :=
    div_le_div_of_nonneg_right hW_energy (by positivity)
  have hfrac_nn : 0 ≤ (∫ x, ‖W x‖ ^ 2) / (4 * Real.pi * t ^ 2) :=
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfrac_nn hfrac_le 3) (by positivity)

/-- The region where minus the potential is at least `G M / R` has at most the volume of a ball of radius `R`. -/
theorem levelSet_volume {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) (hM : 0 < ∫ x, ρ x) {R : ℝ} (hR : 0 < R) :
    volume {x | G * (∫ y, ρ y) / R ≤ -gravPotential G ρ x} ≤ volume (Metric.ball (0 : E3) R) := by
  set M : ℝ := ∫ y, ρ y
  set c : ℝ := G * M / R
  have hc : 0 < c := by positivity
  let u : E3 → ℝ := fun x => -gravPotential G ρ x
  let g : E3 → E3 := gravField G ρ
  let w : E3 → ℝ := fun x => min (u x) c
  let W : E3 → E3 := ({x | u x < c}).indicator g
  have hu_meas : AEStronglyMeasurable u volume :=
    (grav_integrable G hρ.integrable).2.2.1.aestronglyMeasurable.neg
  have hg_meas : AEStronglyMeasurable g volume :=
    (grav_integrable G hρ.integrable).2.2.2.aestronglyMeasurable
  set u' := hu_meas.mk u
  have hu'_meas : Measurable u' := hu_meas.stronglyMeasurable_mk.measurable
  have hu_ae : u =ᵐ[volume] u' := hu_meas.ae_eq_mk
  have hw_meas : AEStronglyMeasurable w volume := by
    refine (hu'_meas.min (measurable_const : Measurable fun _ : E3 => c)).aestronglyMeasurable.congr ?_
    filter_upwards [hu_ae] with x hx
    simp only [w, hx]
  have hW_meas : AEStronglyMeasurable W volume := by
    refine (hg_meas.indicator (measurableSet_lt hu'_meas (measurable_const : Measurable fun _ : E3 => c))).congr ?_
    filter_upwards [hu_ae] with x hx
    simp only [W, indicator_apply, mem_setOf_eq, hx]
  have hu_grad : HasDirichletGrad u g := grav_dirichlet G hρ.integrable hρ.memLp
  have hw_grad : HasDirichletGrad w W := hu_grad.min_const hu_meas hg_meas hc
  have hpair := grav_pairing G hρ.integrable hρ.memLp hw_grad hw_meas hW_meas
  have hW_energy : ∫ x, ‖W x‖ ^ 2 ≤ 4 * Real.pi * G * (M * c) := by
    have hinner : ∀ x, ⟪gravField G ρ x, W x⟫ = ‖W x‖ ^ 2 := by
      intro x
      by_cases hx : u x < c
      · simp [W, g, hx, real_inner_self_eq_norm_sq]
      · simp [W, hx]
    have heq : ∫ x, ‖W x‖ ^ 2 = 4 * Real.pi * G * ∫ x, ρ x * w x := by
      simpa only [hinner] using hpair.2
    rw [heq]
    have hmono : ∫ x, ρ x * w x ≤ M * c := by
      calc ∫ x, ρ x * w x ≤ ∫ x, ρ x * c :=
            integral_mono hpair.1 (hρ.integrable.mul_const c)
              fun x => mul_le_mul_of_nonneg_left (min_le_right _ _) (hρ.nonneg x)
        _ = M * c := integral_mul_const c ρ
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  have hlevel_s : ∀ s : ℝ, 0 < s → s < 1 →
      volume {x | c ≤ u x} ≤ ENNReal.ofReal (4 / 3 * Real.pi * (R / s ^ 2) ^ 3) := by
    intro s hs0 hs1
    have hstep := levelSet_volume_le_of_dirichlet hc hs0 hs1 hw_meas hW_meas hw_grad hW_energy
    have heq_ratio : (4 * Real.pi * G * (M * c)) / (4 * Real.pi * (s * c) ^ 2) = R / s ^ 2 := by
      dsimp [c]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hG_ne : G ≠ 0 := hG.ne'
      have hM_ne : M ≠ 0 := hM.ne'
      have hR_ne : R ≠ 0 := hR.ne'
      have hs_ne : s ≠ 0 := hs0.ne'
      field_simp <;> ring
    rwa [heq_ratio] at hstep
  change volume {x | c ≤ u x} ≤ volume (Metric.ball (0 : E3) R)
  rw [volume_ball_e3 hR.le]
  let sk : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h1.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using this
  have hsk_tendsto : Tendsto sk atTop (𝓝 (1 : ℝ)) := by
    simpa [sk] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hlim_s : Tendsto (fun k => ENNReal.ofReal (4 / 3 * Real.pi * (R / sk k ^ 2) ^ 3))
      atTop (𝓝 (ENNReal.ofReal (4 / 3 * Real.pi * R ^ 3))) := by
    have hreal : Tendsto (fun k => 4 / 3 * Real.pi * (R / sk k ^ 2) ^ 3)
        atTop (𝓝 (4 / 3 * Real.pi * R ^ 3)) := by
      have hsq : Tendsto (fun k => sk k ^ 2) atTop (𝓝 (1 ^ 2 : ℝ)) := hsk_tendsto.pow 2
      have hdiv : Tendsto (fun k => R / sk k ^ 2) atTop (𝓝 (R / (1 ^ 2 : ℝ))) :=
        (tendsto_const_nhds (x := R)).div hsq (by norm_num)
      simpa using (hdiv.pow 3).const_mul (4 / 3 * Real.pi)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine ge_of_tendsto hlim_s (Eventually.of_forall fun k => ?_)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfrac_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  exact hlevel_s (sk k) (sub_pos.mpr hfrac_lt) (by dsimp [sk]; linarith)

end MagneticThreshold

end
