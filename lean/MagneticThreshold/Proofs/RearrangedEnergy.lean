/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Rearrange
public import MagneticThreshold.Proofs.HardyLittlewood
public import MagneticThreshold.Proofs.GravDirichlet
public import MagneticThreshold.Proofs.LipTest
public import MagneticThreshold.Proofs.PolyaSzego
public import MagneticThreshold.Proofs.WeakLimit

/-! # The gravitational energy of rearranged gas -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- A lower bound for the energy by a trial potential that is only Lipschitz. -/
theorem gravEnergy_trial_lipschitz {G : ℝ} (hG : 0 < G) {σ : E3 → ℝ} (hσ : IsDensity σ) {v : E3 → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) (hs : HasCompactSupport v) :
    (∫ x, σ x * v x) - 1 / (8 * Real.pi * G) * ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤ |gravEnergy G σ| := by
  have hg : MemLp (gravField G σ) 2 volume := gravField_memLp G hσ.integrable hσ.memLp
  have hd := memLp_fderiv_lipschitz hv hs
  have h1 := (gravField_weakDiv G hσ.integrable).lipschitz_test ⟨K, hv⟩ hs
  have hig : Integrable fun x => ‖gravField G σ x‖ ^ 2 := hg.integrable_norm_pow two_ne_zero
  have hid : Integrable fun x => ‖fderiv ℝ v x‖ ^ 2 := hd.integrable_norm_pow two_ne_zero
  have hb : ∀ x, |fderiv ℝ v x (gravField G σ x)| ≤ 1 / 2 * ‖gravField G σ x‖ ^ 2 + 1 / 2 * ‖fderiv ℝ v x‖ ^ 2 := by
    intro x
    have h2 := (fderiv ℝ v x).le_opNorm (gravField G σ x)
    rw [Real.norm_eq_abs] at h2
    nlinarith [sq_nonneg (‖fderiv ℝ v x‖ - ‖gravField G σ x‖)]
  have hib := (hig.const_mul (1 / 2)).add (hid.const_mul (1 / 2))
  have hm : AEStronglyMeasurable (fun x => fderiv ℝ v x (gravField G σ x)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hd.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hi : Integrable fun x => fderiv ℝ v x (gravField G σ x) := hib.mono' hm (ae_of_all _ hb)
  have h3 : ∫ x, fderiv ℝ v x (gravField G σ x) ≤ 1 / 2 * (∫ x, ‖gravField G σ x‖ ^ 2) + 1 / 2 * ∫ x, ‖fderiv ℝ v x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hig.const_mul _) (hid.const_mul _)]
    exact integral_mono hi hib fun x => (le_abs_self _).trans (hb x)
  have h4 : ∫ x, fderiv ℝ v x (gravField G σ x) = 4 * Real.pi * G * ∫ x, σ x * v x := by
    rw [h1, ← integral_neg, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [h4] at h3
  rw [abs_gravEnergy hG]
  have hπ := Real.pi_pos
  have h5 : (∫ x, σ x * v x) = 1 / (4 * Real.pi * G) * (4 * Real.pi * G * ∫ x, σ x * v x) := by field_simp
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / (4 * Real.pi * G))
  rw [← h5] at h6
  have h7 : 1 / (4 * Real.pi * G) * (1 / 2 * (∫ x, ‖gravField G σ x‖ ^ 2) + 1 / 2 * ∫ x, ‖fderiv ℝ v x‖ ^ 2) =
      1 / (8 * Real.pi * G) * (∫ x, ‖gravField G σ x‖ ^ 2) + 1 / (8 * Real.pi * G) * ∫ x, ‖fderiv ℝ v x‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- The rearrangement of a function with compact support has compact support. -/
theorem IsRearrangement.hasCompactSupport {v τ : E3 → ℝ} (hs : HasCompactSupport v) (hτ : IsRearrangement v τ) : HasCompactSupport τ := by
  have hA : volume (tsupport v) < ⊤ := hs.isCompact.measure_lt_top
  have hlim : Tendsto (fun R : ℝ => volume (Metric.ball (0 : E3) R)) atTop (𝓝 ⊤) := by
    have h1 : (fun R : ℝ => volume (Metric.ball (0 : E3) R)) = fun R : ℝ => ENNReal.ofReal (R ^ 3) * volume (Metric.ball (0 : E3) 1) := by
      funext R
      rcases le_or_gt 0 R with hR | hR
      · rw [Measure.addHaar_ball volume (0 : E3) hR, finrank_euclideanSpace_fin]
      · have h2 : R ^ 3 ≤ 0 := by nlinarith [sq_nonneg R]
        rw [Metric.ball_eq_empty.2 hR.le, measure_empty, ENNReal.ofReal_of_nonpos h2, zero_mul]
    rw [h1]
    have h2 : volume (Metric.ball (0 : E3) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
    have h3 := ENNReal.Tendsto.mul_const (b := volume (Metric.ball (0 : E3) 1)) (ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop (α := ℝ) three_ne_zero))
      (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul h2] at h3
  obtain ⟨R, hR1, hR0⟩ := ((hlim.eventually (lt_mem_nhds hA)).and (eventually_gt_atTop 0)).exists
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  by_contra hne
  have hpos : 0 < τ x := lt_of_le_of_ne (hτ.nonneg x) (Ne.symm hne)
  have h1 : volume {y | τ x / 2 < τ y} ≤ volume (tsupport v) := by
    rw [hτ.volume_eq _ (half_pos hpos)]
    refine measure_mono fun y hy => subset_tsupport v ?_
    exact ((half_pos hpos).trans hy).ne'
  have h2 : volume (Metric.ball (0 : E3) R) ≤ volume {y | τ x / 2 < τ y} := by
    rw [← measure_diff_null (s := Metric.ball (0 : E3) R) (measure_singleton 0)]
    refine measure_mono fun y hy => ?_
    have h3 := hτ.decreasing y x (norm_pos_iff.2 hy.2) ((mem_ball_zero_iff.1 hy.1).le.trans hx.le)
    exact (half_lt_self hpos).trans_le h3
  exact absurd (h2.trans h1) (not_le.2 hR1)

theorem integrable_density_mul {ρ v : E3 → ℝ} (hρ : IsDensity ρ) (hv : Continuous v) (hs : HasCompactSupport v) : Integrable fun x => ρ x * v x :=
  hρ.integrable.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hv hs

/-- The trial value of a density with a Lipschitz function is not larger than the energy of the rearranged density. -/
theorem trial_le_rearranged {G : ℝ} (hG : 0 < G) {ρ σ : E3 → ℝ} (hρ : IsDensity ρ) (hσ : IsRearrangement ρ σ) {v : E3 → ℝ} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hs : HasCompactSupport v) (hv₀ : ∀ x, 0 ≤ v x) :
    (∫ x, ρ x * v x) - 1 / (8 * Real.pi * G) * ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤ |gravEnergy G σ| := by
  obtain ⟨τ, hτ, ⟨K', hK'⟩, hen⟩ := polyaSzego v ⟨K, hv⟩ hs hv₀
  have hσd := hσ.isDensity hρ
  have hτs := hτ.hasCompactSupport hs
  have h1 := hardy_littlewood hρ.integrable.aestronglyMeasurable hρ.nonneg hv.continuous.aestronglyMeasurable hv₀ hσ hτ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_density_mul hρ hv.continuous hs) (ae_of_all _ fun x => mul_nonneg (hρ.nonneg x) (hv₀ x)),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_density_mul hσd hK'.continuous hτs) (ae_of_all _ fun x => mul_nonneg (hσd.nonneg x) (hτ.nonneg x)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => mul_nonneg (hσd.nonneg x) (hτ.nonneg x))] at h1
  have h2 := gravEnergy_trial_lipschitz hG hσd hK' hτs
  have h3 := mul_le_mul_of_nonneg_left hen (by have := Real.pi_pos; positivity : 0 ≤ 1 / (8 * Real.pi * G))
  linarith

/-- The positive part has the smaller gradient. -/
theorem norm_fderiv_posPart_le (φ : E3 → ℝ) (hφ : Continuous φ) (x : E3) : ‖fderiv ℝ (fun y => max (φ y) 0) x‖ ≤ ‖fderiv ℝ φ x‖ := by
  rcases lt_trichotomy (φ x) 0 with h | h | h
  · have h1 : (fun y => max (φ y) 0) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hφ.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact max_eq_right hy.le
    rw [h1.fderiv_eq, fderiv_fun_const]
    simp
  · have h1 : IsLocalMin (fun y => max (φ y) 0) x := Filter.Eventually.of_forall fun y => by
      beta_reduce
      rw [h, max_self]
      exact le_max_right _ _
    rw [h1.fderiv_eq_zero, norm_zero]
    exact norm_nonneg _
  · have h1 : (fun y => max (φ y) 0) =ᶠ[𝓝 x] φ := by
      filter_upwards [hφ.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact max_eq_left hy.le
    rw [h1.fderiv_eq]

/-- The size of the energy does not decrease under rearrangement. -/
theorem gravEnergy_le_of_rearrangement {G : ℝ} (hG : 0 < G) {ρ σ : E3 → ℝ} (hρ : IsDensity ρ) (hσ : IsRearrangement ρ σ) :
    |gravEnergy G ρ| ≤ |gravEnergy G σ| := by
  have hπ := Real.pi_pos
  have hV : MemLp (gravField G ρ) 2 volume := gravField_memLp G hρ.integrable hρ.memLp
  obtain ⟨φ, hφ, -, hlim⟩ := grav_dirichlet G hρ.integrable hρ.memLp
  have key : ∀ m, |gravEnergy G ρ| ≤ |gravEnergy G σ| + 1 / (8 * Real.pi * G) * (eLpNorm (fun x => gradient (φ m) x - gravField G ρ x) 2 volume).toReal ^ 2 := by
    intro m
    obtain ⟨hφ1, hφ2⟩ := hφ m
    obtain ⟨K, hK⟩ := (hφ1.of_le (by simp) : ContDiff ℝ 1 (φ m)).lipschitzWith_of_hasCompactSupport hφ2 one_ne_zero
    have hvL : LipschitzWith K fun x => max (φ m x) 0 := hK.max_const 0
    have hvs : HasCompactSupport fun x => max (φ m x) 0 := hφ2.comp_left (g := fun a : ℝ => max a 0) (max_self 0)
    have h1 := trial_le_rearranged hG hρ hσ hvL hvs fun x => le_max_right _ _
    have hd := memLp_fderiv_lipschitz hK hφ2
    have hid : Integrable fun x => ‖fderiv ℝ (φ m) x‖ ^ 2 := hd.integrable_norm_pow two_ne_zero
    have h2 : ∫ x, ‖fderiv ℝ (fun y => max (φ m y) 0) x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ (φ m) x‖ ^ 2 :=
      integral_mono ((memLp_fderiv_lipschitz hvL hvs).integrable_norm_pow two_ne_zero) hid fun x =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_posPart_le _ hφ1.continuous x) 2
    have h3 : ∫ x, ρ x * φ m x ≤ ∫ x, ρ x * max (φ m x) 0 :=
      integral_mono (integrable_density_mul hρ hφ1.continuous hφ2) (integrable_density_mul hρ hvL.continuous hvs) fun x =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (hρ.nonneg x)
    have h4 : ∫ x, fderiv ℝ (φ m) x (gravField G ρ x) = 4 * Real.pi * G * ∫ x, ρ x * φ m x := by
      rw [(gravField_weakDiv G hρ.integrable).2.2 (φ m) (hφ m), ← integral_neg, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have hgm : MemLp (fun x => gradient (φ m) x) 2 volume := by
      refine hd.of_le ?_ (ae_of_all _ fun x => (norm_gradient' _ x).le)
      unfold gradient
      exact (LinearIsometryEquiv.continuous _).comp_aestronglyMeasurable hd.aestronglyMeasurable
    have hdiff : MemLp (fun x => gradient (φ m) x - gravField G ρ x) 2 volume := hgm.sub hV
    have h5 : (eLpNorm (fun x => gradient (φ m) x - gravField G ρ x) 2 volume).toReal ^ 2 = ∫ x, ‖gradient (φ m) x - gravField G ρ x‖ ^ 2 := by
      rw [← norm_toLp_sq hdiff, Lp.norm_toLp]
    have hiV : Integrable fun x => ‖gravField G ρ x‖ ^ 2 := hV.integrable_norm_pow two_ne_zero
    have hiD : Integrable fun x => ‖gradient (φ m) x - gravField G ρ x‖ ^ 2 := hdiff.integrable_norm_pow two_ne_zero
    have h6 : 2 * ∫ x, fderiv ℝ (φ m) x (gravField G ρ x) =
        (∫ x, ‖fderiv ℝ (φ m) x‖ ^ 2) + (∫ x, ‖gravField G ρ x‖ ^ 2) - ∫ x, ‖gradient (φ m) x - gravField G ρ x‖ ^ 2 := by
      have hsum : Integrable fun x => ‖fderiv ℝ (φ m) x‖ ^ 2 + ‖gravField G ρ x‖ ^ 2 := hid.add hiV
      rw [← integral_add hid hiV, ← integral_sub hsum hiD, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      beta_reduce
      rw [norm_sub_sq_real, inner_gradient', norm_gradient']
      ring
    rw [h5]
    have h7 := abs_gravEnergy hG ρ
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (8 * Real.pi * G))
    have h9 : ∫ x, ρ x * φ m x = 1 / (8 * Real.pi * G) * (2 * ∫ x, fderiv ℝ (φ m) x (gravField G ρ x)) := by
      rw [h4]
      field_simp
      ring
    rw [h6] at h9
    have h10 : 1 / (8 * Real.pi * G) * ((∫ x, ‖fderiv ℝ (φ m) x‖ ^ 2) + (∫ x, ‖gravField G ρ x‖ ^ 2) - ∫ x, ‖gradient (φ m) x - gravField G ρ x‖ ^ 2) =
        1 / (8 * Real.pi * G) * (∫ x, ‖fderiv ℝ (φ m) x‖ ^ 2) + 1 / (8 * Real.pi * G) * (∫ x, ‖gravField G ρ x‖ ^ 2) -
          1 / (8 * Real.pi * G) * ∫ x, ‖gradient (φ m) x - gravField G ρ x‖ ^ 2 := by ring
    linarith
  have h1 : Tendsto (fun m => |gravEnergy G σ| + 1 / (8 * Real.pi * G) * (eLpNorm (fun x => gradient (φ m) x - gravField G ρ x) 2 volume).toReal ^ 2) atTop
      (𝓝 (|gravEnergy G σ| + 1 / (8 * Real.pi * G) * 0 ^ 2)) := by
    have h2 : Tendsto (fun m => (eLpNorm (fun x => gradient (φ m) x - gravField G ρ x) 2 volume).toReal) atTop (𝓝 0) := by
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
      rw [ENNReal.toReal_zero] at h3
      exact h3
    exact tendsto_const_nhds.add ((h2.pow 2).const_mul _)
  have h2 := ge_of_tendsto' h1 key
  simpa using h2

/-- A part of the gas with the mass `m` has at most the energy of the innermost mass `m` of the rearranged gas. -/
theorem gravEnergy_le_innermost {G : ℝ} (hG : 0 < G) {ρ ρ₂ σ : E3 → ℝ} (hρ : IsDensity ρ) (hρ₂ : IsDensity ρ₂)
    (hle : ∀ x, ρ₂ x ≤ ρ x) (hσ : IsRearrangement ρ σ) {R : ℝ} (hR : 0 ≤ R)
    (hm : ∫ x in Metric.closedBall 0 R, σ x = ∫ x, ρ₂ x) :
    |gravEnergy G ρ₂| ≤ |gravEnergy G ((Metric.closedBall 0 R).indicator σ)| := by
  let S : Set E3 := Metric.closedBall 0 R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  obtain ⟨τ, hτ⟩ := exists_rearrangement hρ₂.nonneg hρ₂.integrable
  have hτd := hτ.isDensity hρ₂
  have hσd := hσ.isDensity hρ
  have hσSm : Measurable (S.indicator σ) := hσ.measurable.indicator hS
  have hσS₀ : ∀ x, 0 ≤ S.indicator σ x := fun x => indicator_nonneg (fun x _ => hσ.nonneg x) x
  have hσSd : IsDensity (S.indicator σ) := hσd.of_le hσSm.aestronglyMeasurable hσS₀ fun x => indicator_le_self' (fun x _ => hσ.nonneg x) x
  refine (gravEnergy_le_of_rearrangement hG hρ₂ hτ).trans ?_
  rw [← ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), gravEnergy_lpot hG hτd, gravEnergy_lpot hG hσSd]
  refine mul_le_mul_right ?_ _
  have hfin : ∫⁻ x, ENNReal.ofReal (τ x) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hτ.measurable.aestronglyMeasurable (ae_of_all _ hτ.nonneg)).2 hτd.integrable
  have hmass : ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (σ x) = ∫⁻ x, ENNReal.ofReal (τ x) := by
    rw [hτ.lintegral_eq hρ₂, ← ofReal_integral_eq_lintegral_ofReal hσd.integrable.integrableOn (ae_of_all _ hσ.nonneg), hm,
      ofReal_integral_eq_lintegral_ofReal hρ₂.integrable (ae_of_all _ hρ₂.nonneg)]
  have hord := hτ.ae_le hρ₂.integrable hσ hle
  have hind : ∀ V : E3 → ℝ≥0∞, ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (σ x) * V x = ∫⁻ x, ENNReal.ofReal (S.indicator σ x) * V x := by
    intro V
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S <;> simp [hx, S]
  have hdecS : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → S.indicator σ y ≤ S.indicator σ x := by
    intro x y hx hxy
    by_cases hy : y ∈ S
    · have hxS : x ∈ S := by
        simp only [S, Metric.mem_closedBall, dist_zero_right] at hy ⊢
        exact hxy.trans hy
      rw [indicator_of_mem hy, indicator_of_mem hxS]
      exact hσ.decreasing x y hx hxy
    · rw [indicator_of_notMem hy]
      exact hσS₀ x
  calc ∫⁻ x, ENNReal.ofReal (τ x) * lpot τ x
      ≤ ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (σ x) * lpot τ x :=
        bathtub hτ.measurable hσ.measurable hτ.nonneg hord hR hfin hmass (measurable_lpot hτ.measurable)
          fun x y hxy => lpot_antitone hτ.measurable hτ.nonneg hτ.decreasing hxy
    _ = ∫⁻ x, ENNReal.ofReal (S.indicator σ x) * lpot τ x := hind _
    _ = ∫⁻ x, ENNReal.ofReal (τ x) * lpot (S.indicator σ) x := lpot_swap hσSm hτ.measurable hσS₀ hτ.nonneg
    _ ≤ ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (σ x) * lpot (S.indicator σ) x :=
        bathtub hτ.measurable hσ.measurable hτ.nonneg hord hR hfin hmass (measurable_lpot hσSm)
          fun x y hxy => lpot_antitone hσSm hσS₀ hdecS hxy
    _ = ∫⁻ x, ENNReal.ofReal (S.indicator σ x) * lpot (S.indicator σ) x := hind _

end MagneticThreshold

end
