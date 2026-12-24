/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DirichletBasic

/-! # The capacity of a ball -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma volume_unitBall_E3 :
    volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, mul_one, Nat.cast_ofNat]
  congr 1
  have h1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have h2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num)]
  rw [h1, h2, Real.Gamma_one_half_eq]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hcube : √Real.pi ^ 3 = Real.pi * √Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  rw [hcube]
  field_simp [hpi.ne']
  ring

private lemma volume_restrict_compl_zero_E3 :
    (volume : Measure E3).restrict ({0}ᶜ : Set E3) = volume := by
  have hae : ({0}ᶜ : Set E3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ, compl_compl]
    exact measure_singleton (0 : E3)
  rw [Measure.restrict_congr_set hae, Measure.restrict_univ]

private lemma map_comap_subtype_coe {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) (μ : Measure α) :
    (μ.comap (Subtype.val : s → α)).map Subtype.val = μ.restrict s := by
  have hemb : MeasurableEmbedding (Subtype.val : s → α) := MeasurableEmbedding.subtype_coe hs
  ext t ht
  rw [Measure.map_apply hemb.measurable ht, Measure.restrict_apply ht,
    Measure.comap_apply Subtype.val hemb.injective (fun u hu => hemb.measurableSet_image' hu) μ
      (hemb.measurable ht)]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
  exact ⟨fun ⟨a, ha, hat, hax⟩ => hax ▸ ⟨hat, ha⟩, fun ⟨hxt, hxs⟩ => ⟨x, hxs, hxt, rfl⟩⟩

private lemma measurePreserving_polar_E3 :
    MeasurePreserving (homeomorphUnitSphereProd E3).toMeasurableEquiv
      ((volume : Measure E3).comap Subtype.val)
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E3)
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  rw [hdim] at hmp
  exact hmp

private lemma integral_volumeIoiPow_two (f : ℝ → ℝ) :
    ∫ r : Ioi (0 : ℝ), f r.1 ∂(Measure.volumeIoiPow 2) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul]
  · have hcongr : ∀ r : Ioi (0 : ℝ),
        (ENNReal.ofReal (r.1 ^ 2)).toReal • f r.1 = r.1 ^ 2 * f r.1 := fun r => by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (sq_nonneg r.1)]
    simp_rw [hcongr]
    exact integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ 2 * f r)
  · exact (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private lemma integrable_polar_E3 {g : E3 → ℝ} (hg : Integrable g volume) :
    Integrable (fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) => g (p.2.1 • p.1.1))
      ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
  let e := (homeomorphUnitSphereProd E3).toMeasurableEquiv
  have he := measurePreserving_polar_E3
  have hsub : Integrable (fun x : ({0}ᶜ : Set E3) => g x.1) ((volume : Measure E3).comap Subtype.val) := by
    have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E3) → E3) :=
      MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E3)).compl
    change Integrable (g ∘ Subtype.val) ((volume : Measure E3).comap Subtype.val)
    rw [← hemb.integrable_map_iff, map_comap_subtype_coe (measurableSet_singleton (0 : E3)).compl]
    exact hg.integrableOn
  have hcomp : Integrable ((fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) => g (e.symm p).1) ∘ e)
      ((volume : Measure E3).comap Subtype.val) := by
    have heq : ((fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) => g (e.symm p).1) ∘ e) =
        fun x : ({0}ᶜ : Set E3) => g x.1 := by
      ext x; simp
    rw [heq]
    exact hsub
  have hint := (he.integrable_comp_emb e.measurableEmbedding).mp hcomp
  exact hint

private lemma integral_polar_E3 (g : E3 → ℝ) (hg : Integrable g volume) :
    ∫ x : E3, g x =
      ∫ w : Metric.sphere (0 : E3) 1,
        (∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • w.1)) ∂(volume : Measure E3).toSphere := by
  let e := (homeomorphUnitSphereProd E3).toMeasurableEquiv
  have he := measurePreserving_polar_E3
  have h1 : ∫ x : E3, g x = ∫ x : ({0}ᶜ : Set E3), g x.1 ∂((volume : Measure E3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton (0 : E3)).compl g, volume_restrict_compl_zero_E3]
  have h2 : ∫ x : ({0}ᶜ : Set E3), g x.1 ∂((volume : Measure E3).comap Subtype.val) =
      ∫ p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ), g (p.2.1 • p.1.1)
        ∂((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hcomp := he.integral_comp' (fun p : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) => g (e.symm p).1)
    have hlhs : (fun x : ({0}ᶜ : Set E3) => g (e.symm (e x)).1) = fun x => g x.1 := by
      ext x; simp
    rw [hlhs] at hcomp
    exact hcomp
  rw [h1, h2, integral_prod _ (integrable_polar_E3 hg)]
  congr 1; ext w
  exact integral_volumeIoiPow_two (fun r => g (r • w.1))

private lemma toSphere_univ_E3_ennreal :
    (volume : Measure E3).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  let e := (homeomorphUnitSphereProd E3).toMeasurableEquiv
  have he := measurePreserving_polar_E3
  let I : Set (Ioi (0 : ℝ)) := {r : Ioi (0 : ℝ) | r.1 < 1}
  let S : Set (Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ)) := Set.univ ×ˢ I
  have hI_meas : MeasurableSet I := measurableSet_lt measurable_subtype_coe measurable_const
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod hI_meas
  have hpre : e ⁻¹' S = Subtype.val ⁻¹' (Metric.ball (0 : E3) 1 \ {0}) := by
    ext ⟨x, hx⟩
    have hnorm_e : (e ⟨x, hx⟩).2.1 = ‖x‖ := by
      have h1 : (e.symm (e ⟨x, hx⟩)).1 = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
      have h2 : (e ⟨x, hx⟩).2.1 • (e ⟨x, hx⟩).1.1 = x := h1
      have hpos : 0 < (e ⟨x, hx⟩).2.1 := (e ⟨x, hx⟩).2.2
      have hsp : ‖(e ⟨x, hx⟩).1.1‖ = 1 := mem_sphere_zero_iff_norm.mp (e ⟨x, hx⟩).1.2
      have h3 : ‖(e ⟨x, hx⟩).2.1 • (e ⟨x, hx⟩).1.1‖ = ‖x‖ := congrArg norm h2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hsp, mul_one] at h3
      exact h3
    have hx0 : x ≠ 0 := by simpa using hx
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, S, I, Set.mem_setOf_eq,
      hnorm_e, Metric.mem_ball, dist_zero_right, Set.mem_diff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨h, hx0⟩, fun h => h.1⟩
  have hlhs : ((volume : Measure E3).comap Subtype.val) (e ⁻¹' S) = ENNReal.ofReal (4 * Real.pi / 3) := by
    rw [hpre]
    have hbm : MeasurableSet (Metric.ball (0 : E3) 1 \ {0}) :=
      Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)
    rw [← Measure.map_apply measurable_subtype_coe hbm,
      map_comap_subtype_coe (measurableSet_singleton (0 : E3)).compl,
      volume_restrict_compl_zero_E3, measure_diff_null (measure_singleton (0 : E3)),
      volume_unitBall_E3]
  have hrhs : ((volume : Measure E3).comap Subtype.val) (e ⁻¹' S) =
      (volume : Measure E3).toSphere Set.univ * Measure.volumeIoiPow 2 I := by
    rw [← Measure.map_apply he.measurable hS_meas, he.map_eq, Measure.prod_prod]
  have hI_val : Measure.volumeIoiPow 2 I = ENNReal.ofReal (1 / 3) := by
    rw [Measure.volumeIoiPow, withDensity_apply _ hI_meas]
    have hmeas_ind : Measurable ((Ioo (0 : ℝ) 1).indicator (fun r : ℝ => ENNReal.ofReal (r ^ 2))) :=
      ((measurable_id.pow_const 2).ennreal_ofReal).indicator measurableSet_Ioo
    have hstep1 : ∫⁻ r in I, ENNReal.ofReal (r.1 ^ 2) ∂((volume : Measure ℝ).comap Subtype.val) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂volume := by
      rw [← lintegral_indicator hI_meas]
      have hcongr : I.indicator (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)) =
          fun r : Ioi (0 : ℝ) => (Ioo (0 : ℝ) 1).indicator (fun s : ℝ => ENNReal.ofReal (s ^ 2)) r.1 := by
        ext r
        by_cases hlt : r.1 < 1
        · have hmem : r.1 ∈ Ioo (0 : ℝ) 1 := ⟨r.2, hlt⟩
          have hmemI : r ∈ I := hlt
          simp only [Set.indicator, if_pos hmemI, if_pos hmem]
        · have hnot : r.1 ∉ Ioo (0 : ℝ) 1 := fun h => hlt h.2
          have hnotI : r ∉ I := hlt
          simp only [Set.indicator, if_neg hnotI, if_neg hnot]
      rw [hcongr, ← lintegral_map hmeas_ind measurable_subtype_coe,
        map_comap_subtype_coe measurableSet_Ioi, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Ioo (0 : ℝ) 1 ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 :=
        inter_eq_left.mpr fun r hr => hr.1
      rw [hinter]
    rw [hstep1]
    have hint : IntegrableOn (fun r : ℝ => r ^ 2) (Ioo 0 1) volume :=
      (continuous_pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun r => sq_nonneg r)]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  have hprod : (volume : Measure E3).toSphere Set.univ * ENNReal.ofReal (1 / 3) =
      ENNReal.ofReal (4 * Real.pi / 3) := by
    rw [← hI_val, ← hrhs, hlhs]
  have h13 : ENNReal.ofReal (1 / 3) * ENNReal.ofReal 3 = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc (volume : Measure E3).toSphere Set.univ
      = (volume : Measure E3).toSphere Set.univ * (ENNReal.ofReal (1 / 3) * ENNReal.ofReal 3) := by
          rw [h13, mul_one]
    _ = ((volume : Measure E3).toSphere Set.univ * ENNReal.ofReal (1 / 3)) * ENNReal.ofReal 3 := by
          rw [mul_assoc]
    _ = ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal 3 := by rw [hprod]
    _ = ENNReal.ofReal (4 * Real.pi) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

private lemma toSphere_univ_E3 :
    ((volume : Measure E3).toSphere Set.univ).toReal = 4 * Real.pi := by
  rw [toSphere_univ_E3_ennreal, ENNReal.toReal_ofReal (by positivity)]

private lemma norm_fderiv_norm_le_one {x : E3} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun y : E3 => ‖y‖) x‖ ≤ 1 := by
  have hdiff : DifferentiableAt ℝ (fun y : E3 => ‖y‖) x :=
    ((contDiffAt_id : ContDiffAt ℝ ∞ (fun y : E3 => y) x).norm ℝ hx).differentiableAt (by simp)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hfd : HasFDerivAt (fun y : E3 => ‖y‖) (fderiv ℝ (fun y : E3 => ‖y‖) x) (x + (0 : ℝ) • v) := by
    rw [h0]; exact hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => ‖x + t • v‖) (fderiv ℝ (fun y : E3 => ‖y‖) x v) 0 :=
    hfd.comp_hasDerivAt 0 hpath
  have htend : Tendsto (fun t : ℝ => ‖t⁻¹ • (‖x + (0 + t) • v‖ - ‖x + (0 : ℝ) • v‖)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (fun y : E3 => ‖y‖) x v‖) :=
    hcomp.tendsto_slope_zero_right.norm
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul, norm_mul, norm_inv,
    Real.norm_eq_abs, abs_of_pos htpos]
  rw [inv_mul_le_iff₀ htpos]
  calc |‖x + t • v‖ - ‖x‖| ≤ ‖(x + t • v) - x‖ := abs_norm_sub_norm_le _ _
    _ = ‖t • v‖ := by simp
    _ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]

private lemma norm_fderiv_comp_norm_le {ψ : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hψ : DifferentiableAt ℝ ψ ‖x‖) :
    ‖fderiv ℝ (fun y : E3 => ψ ‖y‖) x‖ ≤ |deriv ψ ‖x‖| := by
  have hnorm : DifferentiableAt ℝ (fun y : E3 => ‖y‖) x :=
    ((contDiffAt_id : ContDiffAt ℝ ∞ (fun y : E3 => y) x).norm ℝ hx).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun y : E3 => ψ ‖y‖)
      (deriv ψ ‖x‖ • fderiv ℝ (fun y : E3 => ‖y‖) x) x :=
    hψ.hasDerivAt.comp_hasFDerivAt x hnorm.hasFDerivAt
  rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]
  calc |deriv ψ ‖x‖| * ‖fderiv ℝ (fun y : E3 => ‖y‖) x‖
      ≤ |deriv ψ ‖x‖| * 1 := mul_le_mul_of_nonneg_left (norm_fderiv_norm_le_one hx) (abs_nonneg _)
    _ = |deriv ψ ‖x‖| := mul_one _

private lemma exists_bound_deriv_smoothTransition :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K := by
  have hcont : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv (by simp)).abs
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition t₀|, abs_nonneg _, fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact abs_nonneg _
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact abs_nonneg _
    · push_neg at h0 h1
      exact ht₀ ⟨h0, h1⟩

/-- A function that is at least 1 on a ball of radius `R` has `∫ |∇φ|² ≥ 4 π R`. -/
theorem ball_energy_lower {φ : E3 → ℝ} (hφ : IsTest φ) {x₀ : E3} {R : ℝ} (hR : 0 < R) (h : ∀ x ∈ Metric.closedBall x₀ R, 1 ≤ φ x) :
    4 * Real.pi * R ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
  let ψ : E3 → ℝ := fun x => φ (x + x₀)
  have hψ_smooth : ContDiff ℝ ∞ ψ := hφ.1.comp (contDiff_id.add contDiff_const)
  have hψ_supp : HasCompactSupport ψ := hφ.2.comp_homeomorph (Homeomorph.addRight x₀)
  have hψ_ball : ∀ x ∈ Metric.closedBall (0 : E3) R, 1 ≤ ψ x := by
    intro x hx
    apply h
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hψ_fderiv : ∀ x, fderiv ℝ ψ x = fderiv ℝ φ (x + x₀) := by
    intro x
    have h1 : HasFDerivAt φ (fderiv ℝ φ (x + x₀)) (x + x₀) :=
      (hφ.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun y : E3 => y + x₀) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).add_const x₀
    have hcomp := (h1.comp x h2).fderiv
    have heq : (φ ∘ fun y : E3 => y + x₀) = ψ := by
      ext y; simp [ψ]
    rw [heq] at hcomp
    simpa using hcomp
  have hψ_int : ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 = ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by
    simp_rw [hψ_fderiv]
    exact integral_add_right_eq_self (fun y => ‖fderiv ℝ φ y‖ ^ 2) x₀
  rw [← hψ_int]
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E3)).mp hψ_supp.isCompact.isBounded
  let M : ℝ := max M₀ R + 1
  have hRM : R < M := by dsimp [M]; linarith [le_max_right M₀ R]
  have hM_pos : 0 < M := lt_trans hR hRM
  have hψ_zero : ∀ x : E3, M ≤ ‖x‖ → ψ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport ψ := subset_tsupport ψ hne
    have hle : ‖x‖ ≤ M₀ := by
      have := hM₀ hmem
      simpa [Metric.mem_closedBall, dist_eq_norm] using this
    dsimp [M] at hx
    linarith [le_max_left M₀ R]
  have hψ_fderiv_zero : ∀ x : E3, M < ‖x‖ → fderiv ℝ ψ x = 0 := by
    intro x hx
    have hopen : IsOpen {y : E3 | M < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hψ_zero y hy.le
    rw [hev.fderiv_eq]; simp
  let g : E3 → ℝ := fun x => ‖fderiv ℝ ψ x‖ ^ 2
  have hg_cont : Continuous g := ((hψ_smooth.continuous_fderiv (by simp)).norm).pow 2
  have hg_supp : HasCompactSupport g := by
    refine hψ_supp.isCompact.of_isClosed_subset (isClosed_tsupport g) ?_
    refine closure_minimal ?_ (isClosed_tsupport ψ)
    intro x hx
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport ψ hne)
    have hfd : fderiv ℝ ψ x = 0 := by rw [hev.fderiv_eq]; simp
    simp [g, Function.mem_support, hfd] at hx
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  rw [integral_polar_E3 g hg_int]
  have hray : ∀ w : Metric.sphere (0 : E3) 1, R ≤ ∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • w.1) := by
    intro w
    have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    let f : ℝ → ℝ := fun r => ψ (r • w.1)
    have hfR : 1 ≤ f R := by
      apply hψ_ball
      simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, abs_of_pos hR, hw]
    have hfM : f M = 0 := by
      apply hψ_zero
      simp [norm_smul, abs_of_pos hM_pos, hw]
    have hf_deriv : ∀ r : ℝ, HasDerivAt f (fderiv ℝ ψ (r • w.1) w.1) r := by
      intro r
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ (r • w.1)) (r • w.1) :=
        (hψ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t • w.1) w.1 r := by
        simpa using (hasDerivAt_id r).smul_const w.1
      have h3 := h1.comp_hasDerivAt r h2
      have hfun : (ψ ∘ fun t : ℝ => t • w.1) = f := by ext t; rfl
      rw [hfun] at h3
      exact h3
    have hderiv_cont : Continuous (fun r : ℝ => fderiv ℝ ψ (r • w.1) w.1) :=
      ((hψ_smooth.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    have hnorm_cont : Continuous (fun r : ℝ => ‖fderiv ℝ ψ (r • w.1)‖) :=
      ((hψ_smooth.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).norm
    have hftc : ∫ r in R..M, fderiv ℝ ψ (r • w.1) w.1 = f M - f R :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hf_deriv r)
        (hderiv_cont.intervalIntegrable R M)
    have hC_ge : 1 ≤ ∫ r in R..M, ‖fderiv ℝ ψ (r • w.1)‖ := by
      calc (1 : ℝ) ≤ f R := hfR
        _ = -(f M - f R) := by rw [hfM]; ring
        _ = -(∫ r in R..M, fderiv ℝ ψ (r • w.1) w.1) := by rw [hftc]
        _ ≤ |∫ r in R..M, fderiv ℝ ψ (r • w.1) w.1| := neg_le_abs _
        _ ≤ ∫ r in R..M, |fderiv ℝ ψ (r • w.1) w.1| :=
            intervalIntegral.abs_integral_le_integral_abs hRM.le
        _ ≤ ∫ r in R..M, ‖fderiv ℝ ψ (r • w.1)‖ := by
            refine intervalIntegral.integral_mono_on hRM.le
              (hderiv_cont.abs.intervalIntegrable R M) (hnorm_cont.intervalIntegrable R M)
              fun r _ => ?_
            calc |fderiv ℝ ψ (r • w.1) w.1| = ‖fderiv ℝ ψ (r • w.1) w.1‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖fderiv ℝ ψ (r • w.1)‖ * ‖w.1‖ := ContinuousLinearMap.le_opNorm _ w.1
              _ = ‖fderiv ℝ ψ (r • w.1)‖ := by rw [hw, mul_one]
    let a : ℝ → ℝ := fun r => r * ‖fderiv ℝ ψ (r • w.1)‖
    let b : ℝ → ℝ := fun r => r⁻¹
    let A : ℝ := ∫ r in R..M, a r ^ 2
    let B : ℝ := ∫ r in R..M, b r ^ 2
    let C : ℝ := ∫ r in R..M, a r * b r
    have ha_cont : ContinuousOn a (Icc R M) := (continuous_id.mul hnorm_cont).continuousOn
    have hb_cont : ContinuousOn b (Icc R M) :=
      continuousOn_id.inv₀ fun r hr => ne_of_gt (lt_of_lt_of_le hR hr.1)
    have hA_int : IntervalIntegrable (fun r => a r ^ 2) volume R M :=
      (ha_cont.pow 2).intervalIntegrable_of_Icc hRM.le
    have hB_int : IntervalIntegrable (fun r => b r ^ 2) volume R M :=
      (hb_cont.pow 2).intervalIntegrable_of_Icc hRM.le
    have hC_int : IntervalIntegrable (fun r => a r * b r) volume R M :=
      (ha_cont.mul hb_cont).intervalIntegrable_of_Icc hRM.le
    have hB_eq : B = R⁻¹ - M⁻¹ := by
      have hderiv_inv : ∀ r ∈ uIcc R M, HasDerivAt (fun s : ℝ => -s⁻¹) (b r ^ 2) r := by
        intro r hr
        rw [uIcc_of_le hRM.le] at hr
        have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hR hr.1)
        have hd := (hasDerivAt_inv hr0).neg
        convert hd using 1
        dsimp [b]
        rw [neg_neg, inv_pow]
      have hftcB := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_inv hB_int
      dsimp [B]
      rw [hftcB]; ring
    have hB_pos : 0 < B := by
      rw [hB_eq, sub_pos]
      exact inv_strictAnti₀ hR hRM
    have hB_le : B ≤ R⁻¹ := by
      rw [hB_eq]
      have : 0 < M⁻¹ := inv_pos.mpr hM_pos
      linarith
    have hC_eq : C = ∫ r in R..M, ‖fderiv ℝ ψ (r • w.1)‖ := by
      dsimp [C]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hRM.le] at hr
      have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hR hr.1)
      dsimp [a, b]
      rw [mul_comm r, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
    have h1C : 1 ≤ C := by rw [hC_eq]; exact hC_ge
    let t : ℝ := C / B
    have hquad : 0 ≤ A - 2 * t * C + t ^ 2 * B := by
      have hnonneg : 0 ≤ ∫ r in R..M, (a r - t * b r) ^ 2 :=
        intervalIntegral.integral_nonneg hRM.le fun r _ => sq_nonneg _
      have hexpand : ∀ r, (a r - t * b r) ^ 2 = a r ^ 2 - (2 * t) * (a r * b r) + t ^ 2 * b r ^ 2 := by
        intro r; ring
      simp_rw [hexpand] at hnonneg
      rw [intervalIntegral.integral_add (hA_int.sub (hC_int.const_mul (2 * t))) (hB_int.const_mul (t ^ 2)),
        intervalIntegral.integral_sub hA_int (hC_int.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
      exact hnonneg
    have hCS : C ^ 2 ≤ A * B := by
      have hident : A - 2 * t * C + t ^ 2 * B = A - C ^ 2 / B := by
        dsimp [t]
        field_simp [hB_pos.ne']
        ring
      rw [hident, sub_nonneg, div_le_iff₀ hB_pos] at hquad
      exact hquad
    have hA_nonneg : 0 ≤ A := intervalIntegral.integral_nonneg hRM.le fun r _ => sq_nonneg _
    have hR_le_A : R ≤ A := by
      have h1_le : 1 ≤ A * R⁻¹ := by
        calc (1 : ℝ) ≤ C ^ 2 := by nlinarith
          _ ≤ A * B := hCS
          _ ≤ A * R⁻¹ := mul_le_mul_of_nonneg_left hB_le hA_nonneg
      have := mul_le_mul_of_nonneg_right h1_le hR.le
      rw [one_mul, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at this
      exact this
    have hA_eq : A = ∫ r in Ioc R M, r ^ 2 * g (r • w.1) := by
      dsimp [A, a, g]
      simp_rw [mul_pow]
      rw [intervalIntegral.integral_of_le hRM.le]
    have hIoi_int : IntegrableOn (fun r : ℝ => r ^ 2 * g (r • w.1)) (Ioi (0 : ℝ)) volume := by
      have hcont_r : Continuous (fun r : ℝ => r ^ 2 * g (r • w.1)) :=
        (continuous_pow 2).mul (hg_cont.comp (continuous_id.smul continuous_const))
      have hint_Ioc : IntegrableOn (fun r : ℝ => r ^ 2 * g (r • w.1)) (Ioc 0 M) volume :=
        hcont_r.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_ind : Integrable ((Ioc 0 M).indicator (fun r : ℝ => r ^ 2 * g (r • w.1))) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr hint_Ioc
      refine hint_ind.integrableOn.congr_fun (fun r hr => ?_) measurableSet_Ioi
      by_cases hrM : r ≤ M
      · have hmem : r ∈ Ioc 0 M := ⟨hr, hrM⟩
        simp only [Set.indicator, if_pos hmem]
      · push_neg at hrM
        have hnot : r ∉ Ioc 0 M := fun h => not_lt.mpr h.2 hrM
        simp only [Set.indicator, if_neg hnot]
        have hnorm_gt : M < ‖r • w.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hw, mul_one]; exact hrM
        have hfd0 := hψ_fderiv_zero (r • w.1) hnorm_gt
        simp [g, hfd0]
    calc R ≤ A := hR_le_A
      _ = ∫ r in Ioc R M, r ^ 2 * g (r • w.1) := hA_eq
      _ ≤ ∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • w.1) := by
          refine setIntegral_mono_set hIoi_int
            (Eventually.of_forall fun r => mul_nonneg (sq_nonneg r) (sq_nonneg _))
            (Eventually.of_forall fun r hr => lt_trans hR hr.1)
  have houter_int : Integrable (fun w : Metric.sphere (0 : E3) 1 =>
      ∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • w.1)) (volume : Measure E3).toSphere := by
    have hprod_int := (integrable_polar_E3 hg_int).integral_prod_left
    have heq : (fun w : Metric.sphere (0 : E3) 1 =>
        ∫ r : Ioi (0 : ℝ), g (r.1 • w.1) ∂(Measure.volumeIoiPow 2)) =
        fun w : Metric.sphere (0 : E3) 1 => ∫ r in Ioi (0 : ℝ), r ^ 2 * g (r • w.1) := by
      ext w
      exact integral_volumeIoiPow_two (fun r => g (r • w.1))
    rw [← heq]
    exact hprod_int
  have hfin : IsFiniteMeasure (volume : Measure E3).toSphere := by
    constructor
    rw [toSphere_univ_E3_ennreal]
    exact ENNReal.ofReal_lt_top
  have hconst_int : Integrable (fun _ : Metric.sphere (0 : E3) 1 => R) (volume : Measure E3).toSphere :=
    integrable_const R
  have hmono := integral_mono hconst_int houter_int hray
  rw [integral_const, Measure.real_def, smul_eq_mul, toSphere_univ_E3] at hmono
  exact hmono

/-- There are test functions `φ ≥ 0`, at least 1 on the ball, with `∫ |∇φ|²` as close to `4 π R` as we like. -/
theorem ball_energy_upper (x₀ : E3) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ φ : E3 → ℝ, IsTest φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ Metric.closedBall x₀ R, 1 ≤ φ x) ∧ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ≤ 4 * Real.pi * R + ε := by
  obtain ⟨K, hK_nonneg, hK⟩ := exists_bound_deriv_smoothTransition
  let C : ℝ := 4 * (K + 1) ^ 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let δ : ℝ := min R (ε / (8 * Real.pi * C))
  have hδ_pos : 0 < δ := lt_min hR (by positivity)
  have hδ_le_R : δ ≤ R := min_le_left _ _
  have hδ_bound : 4 * Real.pi * (δ * C) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (8 * Real.pi * C) := min_le_right _ _
    have h2 : 0 < 4 * Real.pi * C := by positivity
    calc 4 * Real.pi * (δ * C) = δ * (4 * Real.pi * C) := by ring
      _ ≤ (ε / (8 * Real.pi * C)) * (4 * Real.pi * C) :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = ε / 2 := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi, hC_pos.ne']
          ring
  let M : ℝ := max (3 * R) (8 * Real.pi * C * R ^ 2 / ε)
  have h3R_le_M : 3 * R ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hRδ_lt_M : R + δ < M := by linarith
  have hM_bound : 4 * Real.pi * (C * R ^ 2 / M) ≤ ε / 2 := by
    have h1 : 8 * Real.pi * C * R ^ 2 / ε ≤ M := le_max_right _ _
    have h2 : 4 * Real.pi * (C * R ^ 2) ≤ (ε / 2) * M := by
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ε / 2)
      have h4 : (ε / 2) * (8 * Real.pi * C * R ^ 2 / ε) = 4 * Real.pi * (C * R ^ 2) := by
        field_simp [hε.ne']
        ring
      linarith
    calc 4 * Real.pi * (C * R ^ 2 / M) = (4 * Real.pi * (C * R ^ 2)) / M := by ring
      _ ≤ ((ε / 2) * M) / M := div_le_div_of_nonneg_right h2 hM_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) hM_pos.ne'
  let η₁ : ℝ → ℝ := fun r => Real.smoothTransition ((r - R) / δ)
  let η₂ : ℝ → ℝ := fun r => 1 - Real.smoothTransition ((r - M) / M)
  let ψ : ℝ → ℝ := fun r => (1 - η₁ r * (1 - R / r)) * η₂ r
  let φ : E3 → ℝ := fun x => ψ ‖x - x₀‖
  have hst_smooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hη₁_smooth : ContDiff ℝ ∞ η₁ :=
    hst_smooth.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hη₂_smooth : ContDiff ℝ ∞ η₂ :=
    contDiff_const.sub (hst_smooth.comp ((contDiff_id.sub contDiff_const).div_const M))
  have hη₁_nonneg : ∀ r, 0 ≤ η₁ r := fun r => Real.smoothTransition.nonneg ((r - R) / δ)
  have hη₁_le_one : ∀ r, η₁ r ≤ 1 := fun r => Real.smoothTransition.le_one ((r - R) / δ)
  have hη₂_nonneg : ∀ r, 0 ≤ η₂ r := fun r => sub_nonneg.mpr (Real.smoothTransition.le_one ((r - M) / M))
  have hη₂_le_one : ∀ r, η₂ r ≤ 1 := fun r => by
    dsimp [η₂]; linarith [Real.smoothTransition.nonneg ((r - M) / M)]
  have hη₁_zero : ∀ r, r ≤ R → η₁ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hδ_pos.le)
  have hη₁_one : ∀ r, R + δ ≤ r → η₁ r = 1 := fun r hr => by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hδ_pos]; linarith
  have hη₂_one : ∀ r, r ≤ M → η₂ r = 1 := fun r hr => by
    dsimp [η₂]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hM_pos.le), sub_zero]
  have hη₂_zero : ∀ r, 2 * M ≤ r → η₂ r = 0 := fun r hr => by
    dsimp [η₂]
    have hge : 1 ≤ (r - M) / M := by rw [one_le_div hM_pos]; linarith
    rw [Real.smoothTransition.one_of_one_le hge, sub_self]
  have hη₁_deriv : ∀ r, |deriv η₁ r| ≤ K / δ := by
    intro r
    have hd1 : HasDerivAt (fun s : ℝ => (s - R) / δ) (1 / δ) r :=
      ((hasDerivAt_id r).sub_const R).div_const δ
    have hd2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((r - R) / δ)) ((r - R) / δ) :=
      (hst_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd : HasDerivAt η₁ (deriv Real.smoothTransition ((r - R) / δ) * (1 / δ)) r := by
      have h0 := hd2.comp r hd1
      have h1 := h0.congr_of_eventuallyEq
        (show η₁ =ᶠ[𝓝 r] _ from Eventually.of_forall fun s => by simp [η₁])
      convert h1 using 1
    rw [hd.deriv, abs_mul, abs_div, abs_one, abs_of_pos hδ_pos, mul_one_div]
    exact div_le_div_of_nonneg_right (hK _) hδ_pos.le
  have hη₂_deriv : ∀ r, |deriv η₂ r| ≤ K / M := by
    intro r
    have hd1 : HasDerivAt (fun s : ℝ => (s - M) / M) (1 / M) r :=
      ((hasDerivAt_id r).sub_const M).div_const M
    have hd2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((r - M) / M)) ((r - M) / M) :=
      (hst_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd : HasDerivAt η₂ (-(deriv Real.smoothTransition ((r - M) / M) * (1 / M))) r := by
      have h0 := (hasDerivAt_const r (1 : ℝ)).sub (hd2.comp r hd1)
      have h1 := h0.congr_of_eventuallyEq
        (show η₂ =ᶠ[𝓝 r] _ from Eventually.of_forall fun s => by simp [η₂])
      convert h1 using 1
      ring
    rw [hd.deriv, abs_neg, abs_mul, abs_div, abs_one, abs_of_pos hM_pos, mul_one_div]
    exact div_le_div_of_nonneg_right (hK _) hM_pos.le
  have hψ_one : ∀ r, r ≤ R → ψ r = 1 := fun r hr => by
    dsimp [ψ]
    rw [hη₁_zero r hr, hη₂_one r (by linarith)]
    ring
  have hψ_zero : ∀ r, 2 * M ≤ r → ψ r = 0 := fun r hr => by
    dsimp [ψ]
    rw [hη₂_zero r hr, mul_zero]
  have hψ_nonneg : ∀ r, 0 ≤ r → 0 ≤ ψ r := by
    intro r _
    by_cases hr : r ≤ R
    · rw [hψ_one r hr]; exact zero_le_one
    · push_neg at hr
      have hr_pos : 0 < r := lt_trans hR hr
      have hdiv_le : R / r ≤ 1 := (div_le_one hr_pos).mpr hr.le
      have hdiv_pos : 0 ≤ R / r := div_nonneg hR.le hr_pos.le
      have h1 : 1 - R / r ≤ 1 := by linarith
      have h2 : 0 ≤ 1 - R / r := by linarith
      have h3 : η₁ r * (1 - R / r) ≤ 1 := by
        calc η₁ r * (1 - R / r) ≤ 1 * 1 :=
              mul_le_mul (hη₁_le_one r) h1 h2 zero_le_one
          _ = 1 := one_mul 1
      exact mul_nonneg (sub_nonneg.mpr h3) (hη₂_nonneg r)
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr : r < R
    · have hev : ψ =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hr] with s hs
        exact hψ_one s hs.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push_neg at hr
      have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hR hr)
      have hdiv : ContDiffAt ℝ ∞ (fun s : ℝ => R / s) r :=
        contDiffAt_const.div contDiffAt_id hr0
      exact (contDiffAt_const.sub (hη₁_smooth.contDiffAt.mul (contDiffAt_const.sub hdiv))).mul
        hη₂_smooth.contDiffAt
  have hφ_smooth : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = x₀
    · rw [hx]
      have hev : φ =ᶠ[𝓝 x₀] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
        dsimp [φ]
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact hψ_one ‖y - x₀‖ hy.le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hnorm : ContDiffAt ℝ ∞ (fun y : E3 => ‖y - x₀‖) x :=
        ((contDiffAt_id.sub contDiffAt_const) : ContDiffAt ℝ ∞ (fun y : E3 => y - x₀) x).norm ℝ (sub_ne_zero.mpr hx)
      exact hψ_smooth.contDiffAt.comp x hnorm
  have hφ_supp : HasCompactSupport φ := by
    refine (isCompact_closedBall x₀ (2 * M)).of_isClosed_subset (isClosed_tsupport φ) ?_
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    have h0 : φ x = 0 := hψ_zero ‖x - x₀‖ hnot.le
    exact hx h0
  refine ⟨φ, ⟨hφ_smooth, hφ_supp⟩, fun x => hψ_nonneg ‖x - x₀‖ (norm_nonneg _), ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    dsimp [φ]
    rw [hψ_one ‖x - x₀‖ hx]
  -- Translate to the origin
  let φ₀ : E3 → ℝ := fun y => ψ ‖y‖
  have hφ₀_smooth : ContDiff ℝ ∞ φ₀ := by
    have : φ₀ = fun y => φ (y + x₀) := by ext y; simp [φ₀, φ]
    rw [this]
    exact hφ_smooth.comp (contDiff_id.add contDiff_const)
  have hφ_fderiv : ∀ x : E3, fderiv ℝ φ x = fderiv ℝ φ₀ (x + (-x₀)) := by
    intro x
    have h1 : HasFDerivAt φ₀ (fderiv ℝ φ₀ (x + (-x₀))) (x + (-x₀)) :=
      (hφ₀_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun y : E3 => y + (-x₀)) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).add_const (-x₀)
    have hcomp := (h1.comp x h2).fderiv
    have heq : (φ₀ ∘ fun y : E3 => y + (-x₀)) = φ := by
      ext y; simp [φ₀, φ, sub_eq_add_neg]
    rw [heq] at hcomp
    simpa using hcomp
  have hint_trans : ∫ x, ‖fderiv ℝ φ x‖ ^ 2 = ∫ y, ‖fderiv ℝ φ₀ y‖ ^ 2 := by
    simp_rw [hφ_fderiv]
    exact integral_add_right_eq_self (fun y => ‖fderiv ℝ φ₀ y‖ ^ 2) (-x₀)
  rw [hint_trans]
  have hpt : ∀ y : E3, ‖fderiv ℝ φ₀ y‖ ^ 2 ≤ (deriv ψ ‖y‖) ^ 2 := by
    intro y
    by_cases hy : y = 0
    · subst hy
      have hev : φ₀ =ᶠ[𝓝 (0 : E3)] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with z hz
        dsimp [φ₀]
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact hψ_one ‖z‖ hz.le
      have hfd0 : fderiv ℝ φ₀ 0 = 0 := by rw [hev.fderiv_eq]; simp
      rw [hfd0, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hle := norm_fderiv_comp_norm_le hy ((hψ_smooth.differentiable (by simp)).differentiableAt)
      calc ‖fderiv ℝ φ₀ y‖ ^ 2 ≤ |deriv ψ ‖y‖| ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (deriv ψ ‖y‖) ^ 2 := sq_abs _
  have hderiv_zero_hi : ∀ r : ℝ, 2 * M < r → deriv ψ r = 0 := by
    intro r hr
    have hev : ψ =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hψ_zero s hs.le
    rw [hev.deriv_eq, deriv_const]
  have hderiv_zero_lo : ∀ r : ℝ, r < R → deriv ψ r = 0 := by
    intro r hr
    have hev : ψ =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      exact hψ_one s hs.le
    rw [hev.deriv_eq, deriv_const]
  have hφ₀_int : Integrable (fun y : E3 => ‖fderiv ℝ φ₀ y‖ ^ 2) volume := by
    have hcont : Continuous (fun y : E3 => ‖fderiv ℝ φ₀ y‖ ^ 2) :=
      ((hφ₀_smooth.continuous_fderiv (by simp)).norm).pow 2
    have hsupp : HasCompactSupport (fun y : E3 => ‖fderiv ℝ φ₀ y‖ ^ 2) := by
      refine (isCompact_closedBall (0 : E3) (2 * M)).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hopen : IsOpen {z : E3 | 2 * M < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : φ₀ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hnot] with z hz
        exact hψ_zero ‖z‖ hz.le
      have hfd0 : fderiv ℝ φ₀ y = 0 := by rw [hev.fderiv_eq]; simp
      simp [Function.mem_support, hfd0] at hy
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hrad_int : Integrable (fun y : E3 => (deriv ψ ‖y‖) ^ 2) volume := by
    have hcont : Continuous (fun y : E3 => (deriv ψ ‖y‖) ^ 2) :=
      ((hψ_smooth.continuous_deriv (by simp)).comp continuous_norm).pow 2
    have hsupp : HasCompactSupport (fun y : E3 => (deriv ψ ‖y‖) ^ 2) := by
      refine (isCompact_closedBall (0 : E3) (2 * M)).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
      have hd0 := hderiv_zero_hi ‖y‖ hnot
      simp [Function.mem_support, hd0] at hy
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hmono_int : ∫ y, ‖fderiv ℝ φ₀ y‖ ^ 2 ≤ ∫ y, (deriv ψ ‖y‖) ^ 2 :=
    integral_mono hφ₀_int hrad_int hpt
  let F : ℝ → ℝ := fun r => r ^ 2 * (deriv ψ r) ^ 2
  have hpolar : ∫ y : E3, (deriv ψ ‖y‖) ^ 2 = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), F r := by
    rw [integral_polar_E3 (fun y => (deriv ψ ‖y‖) ^ 2) hrad_int]
    have hinner : ∀ w : Metric.sphere (0 : E3) 1,
        ∫ r in Ioi (0 : ℝ), r ^ 2 * (deriv ψ ‖r • w.1‖) ^ 2 = ∫ r in Ioi (0 : ℝ), F r := by
      intro w
      have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hpos : 0 < r := hr
      dsimp [F]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hw, mul_one]
    simp_rw [hinner]
    rw [integral_const, Measure.real_def, smul_eq_mul, toSphere_univ_E3]
  have hF_cont : Continuous F :=
    (continuous_pow 2).mul ((hψ_smooth.continuous_deriv (by simp)).pow 2)
  have hIoi_eq : ∫ r in Ioi (0 : ℝ), F r = ∫ r in R..(2 * M), F r := by
    have hR2M : R ≤ 2 * M := by linarith
    rw [intervalIntegral.integral_of_le hR2M, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ r : ℝ ∂volume, r ≠ R := by
      rw [ae_iff]
      simpa using measure_singleton R
    filter_upwards [hae] with r hr_ne
    by_cases h1 : r ∈ Ioc R (2 * M)
    · have h2 : r ∈ Ioi (0 : ℝ) := lt_trans hR h1.1
      simp only [Set.indicator, if_pos h1, if_pos h2]
    · by_cases h2 : r ∈ Ioi (0 : ℝ)
      · simp only [Set.indicator, if_pos h2, if_neg h1]
        have hcases : r < R ∨ 2 * M < r := by
          rcases lt_or_gt_of_ne hr_ne with hlt | hgt
          · exact Or.inl hlt
          · right
            by_contra hle
            push_neg at hle
            exact h1 ⟨hgt, hle⟩
        rcases hcases with hlt | hgt
        · dsimp [F]; rw [hderiv_zero_lo r hlt]; ring
        · dsimp [F]; rw [hderiv_zero_hi r hgt]; ring
      · simp only [Set.indicator, if_neg h2, if_neg h1]
  have hsplit : ∫ r in R..(2 * M), F r =
      (∫ r in R..(R + δ), F r) + (∫ r in (R + δ)..M, F r) + (∫ r in M..(2 * M), F r) := by
    have h1 : (∫ r in R..(R + δ), F r) + (∫ r in (R + δ)..M, F r) = ∫ r in R..M, F r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable R (R + δ)) (hF_cont.intervalIntegrable (R + δ) M)
    have h2 : (∫ r in R..M, F r) + (∫ r in M..(2 * M), F r) = ∫ r in R..(2 * M), F r :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable R M) (hF_cont.intervalIntegrable M (2 * M))
    linarith
  -- Part 1: [R, R + δ]
  have hpiece1 : ∫ r in R..(R + δ), F r ≤ δ * C := by
    have hle_pt : ∀ r ∈ Icc R (R + δ), F r ≤ C := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hR hr.1
      have hr_lt_M : r < M := lt_of_le_of_lt hr.2 hRδ_lt_M
      have hev : ψ =ᶠ[𝓝 r] fun s => 1 - η₁ s * (1 - R / s) := by
        filter_upwards [Iio_mem_nhds hr_lt_M] with s hs
        dsimp [ψ]
        rw [hη₂_one s hs.le, mul_one]
      have hd_div : HasDerivAt (fun s : ℝ => 1 - R / s) (R / r ^ 2) r := by
        have h0 := (hasDerivAt_const r (1 : ℝ)).sub
          ((hasDerivAt_const r R).div (hasDerivAt_id r) hr_pos.ne')
        have h1 := h0.congr_of_eventuallyEq
          (show (fun s : ℝ => 1 - R / s) =ᶠ[𝓝 r] _ from Eventually.of_forall fun s => by simp)
        convert h1 using 1
        simp only [id_eq]; ring
      have hd_η₁ : HasDerivAt η₁ (deriv η₁ r) r :=
        (hη₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd_sub : HasDerivAt (fun s : ℝ => 1 - η₁ s * (1 - R / s))
          (-(deriv η₁ r * (1 - R / r) + η₁ r * (R / r ^ 2))) r := by
        have h0 := (hasDerivAt_const r (1 : ℝ)).sub (hd_η₁.mul hd_div)
        have h1 := h0.congr_of_eventuallyEq
          (show (fun s : ℝ => 1 - η₁ s * (1 - R / s)) =ᶠ[𝓝 r] _ from Eventually.of_forall fun s => by simp)
        convert h1 using 1
        ring
      have hderiv_eq : deriv ψ r = -(deriv η₁ r * (1 - R / r) + η₁ r * (R / r ^ 2)) := by
        rw [hev.deriv_eq, hd_sub.deriv]
      have h1mRr_nonneg : 0 ≤ 1 - R / r := by
        rw [sub_nonneg, div_le_one hr_pos]; exact hr.1
      have h1mRr_le : 1 - R / r ≤ δ / R := by
        have heq : 1 - R / r = (r - R) / r := by rw [sub_div, div_self hr_pos.ne']
        rw [heq]
        calc (r - R) / r ≤ δ / r := div_le_div_of_nonneg_right (by linarith [hr.2]) hr_pos.le
          _ ≤ δ / R := div_le_div_of_nonneg_left hδ_pos.le hR hr.1
      have hterm1 : |deriv η₁ r * (1 - R / r)| ≤ K / R := by
        rw [abs_mul, abs_of_nonneg h1mRr_nonneg]
        calc |deriv η₁ r| * (1 - R / r) ≤ (K / δ) * (δ / R) :=
              mul_le_mul (hη₁_deriv r) h1mRr_le h1mRr_nonneg (div_nonneg hK_nonneg hδ_pos.le)
          _ = K * (δ / δ) / R := by ring
          _ = K / R := by rw [div_self hδ_pos.ne', mul_one]
      have hterm2 : |η₁ r * (R / r ^ 2)| ≤ 1 / R := by
        have hRr2_nonneg : 0 ≤ R / r ^ 2 := div_nonneg hR.le (sq_nonneg r)
        rw [abs_mul, abs_of_nonneg (hη₁_nonneg r), abs_of_nonneg hRr2_nonneg]
        calc η₁ r * (R / r ^ 2) ≤ 1 * (R / R ^ 2) := by
              refine mul_le_mul (hη₁_le_one r) ?_ hRr2_nonneg zero_le_one
              exact div_le_div_of_nonneg_left hR.le (sq_pos_of_pos hR)
                (pow_le_pow_left₀ hR.le hr.1 2)
          _ = (R / R) / R := by ring
          _ = 1 / R := by rw [div_self hR.ne']
      have hderiv_le : |deriv ψ r| ≤ (K + 1) / R := by
        rw [hderiv_eq, abs_neg]
        calc |deriv η₁ r * (1 - R / r) + η₁ r * (R / r ^ 2)|
            ≤ |deriv η₁ r * (1 - R / r)| + |η₁ r * (R / r ^ 2)| := abs_add_le _ _
          _ ≤ K / R + 1 / R := add_le_add hterm1 hterm2
          _ = (K + 1) / R := by ring
      have hr_le_2R : r ≤ 2 * R := by linarith [hr.2]
      dsimp [F, C]
      calc r ^ 2 * (deriv ψ r) ^ 2
          = r ^ 2 * |deriv ψ r| ^ 2 := by rw [sq_abs]
        _ ≤ (2 * R) ^ 2 * ((K + 1) / R) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_le_2R 2)
              (pow_le_pow_left₀ (abs_nonneg _) hderiv_le 2)
              (sq_nonneg _) (sq_nonneg _)
        _ = 4 * (K + 1) ^ 2 * (R / R) ^ 2 := by ring
        _ = 4 * (K + 1) ^ 2 := by rw [div_self hR.ne', one_pow, mul_one]
    have hmono : ∫ r in R..(R + δ), F r ≤ ∫ _ in R..(R + δ), C :=
      intervalIntegral.integral_mono_on (by linarith : R ≤ R + δ)
        (hF_cont.intervalIntegrable R (R + δ)) (continuous_const.intervalIntegrable R (R + δ)) hle_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsimp : (R + δ - R) * C = δ * C := by ring
    linarith
  -- Part 2: [R + δ, M]
  have hpiece2 : ∫ r in (R + δ)..M, F r ≤ R := by
    have hF_on_Ioo : ∀ r ∈ Ioo (R + δ) M, F r = R ^ 2 / r ^ 2 := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      have hev : ψ =ᶠ[𝓝 r] fun s => R / s := by
        filter_upwards [Ioi_mem_nhds hr.1, Iio_mem_nhds hr.2] with s hs1 hs2
        dsimp [ψ]
        rw [hη₁_one s hs1.le, hη₂_one s hs2.le]
        ring
      have hd : HasDerivAt (fun s : ℝ => R / s) (-R / r ^ 2) r := by
        have h0 := (hasDerivAt_const r R).div (hasDerivAt_id r) hr_pos.ne'
        have h1 := h0.congr_of_eventuallyEq
          (show (fun s : ℝ => R / s) =ᶠ[𝓝 r] _ from Eventually.of_forall fun s => by simp)
        convert h1 using 1
        simp only [id_eq]; ring
      have hderiv_eq : deriv ψ r = -R / r ^ 2 := by
        rw [hev.deriv_eq, hd.deriv]
      dsimp [F]
      rw [hderiv_eq]
      calc r ^ 2 * (-R / r ^ 2) ^ 2 = (R ^ 2 / r ^ 2) * (r ^ 2 / r ^ 2) := by ring
        _ = R ^ 2 / r ^ 2 := by rw [div_self (pow_ne_zero 2 hr_pos.ne'), mul_one]
    have heq_int : ∫ r in (R + δ)..M, F r = ∫ r in (R + δ)..M, R ^ 2 / r ^ 2 := by
      rw [intervalIntegral.integral_of_le hRδ_lt_M.le, intervalIntegral.integral_of_le hRδ_lt_M.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hF_on_Ioo
    rw [heq_int]
    have hcont_inv : ContinuousOn (fun r : ℝ => R ^ 2 / r ^ 2) (Icc (R + δ) M) :=
      continuousOn_const.div (continuousOn_id.pow 2)
        fun r hr => pow_ne_zero 2 (ne_of_gt (by linarith [hr.1]))
    have hd_anti : ∀ r ∈ uIcc (R + δ) M, HasDerivAt (fun s : ℝ => -(R ^ 2 / s)) (R ^ 2 / r ^ 2) r := by
      intro r hr
      rw [uIcc_of_le hRδ_lt_M.le] at hr
      have hr0 : r ≠ 0 := ne_of_gt (by linarith [hr.1])
      have h0 := ((hasDerivAt_const r (R ^ 2)).div (hasDerivAt_id r) hr0).neg
      have h1 := h0.congr_of_eventuallyEq
        (show (fun s : ℝ => -(R ^ 2 / s)) =ᶠ[𝓝 r] _ from Eventually.of_forall fun s => by simp)
      convert h1 using 1
      simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_anti
      (hcont_inv.intervalIntegrable_of_Icc hRδ_lt_M.le)]
    have h1 : -(R ^ 2 / M) - -(R ^ 2 / (R + δ)) = R ^ 2 / (R + δ) - R ^ 2 / M := by ring
    rw [h1]
    have hM_term : 0 ≤ R ^ 2 / M := div_nonneg (sq_nonneg R) hM_pos.le
    have hR_term : R ^ 2 / (R + δ) ≤ R := by
      calc R ^ 2 / (R + δ) ≤ R ^ 2 / R :=
            div_le_div_of_nonneg_left (sq_nonneg R) hR (by linarith)
        _ = R := by rw [sq, mul_div_cancel_right₀ R hR.ne']
    linarith
  -- Part 3: [M, 2 * M]
  have hpiece3 : ∫ r in M..(2 * M), F r ≤ C * R ^ 2 / M := by
    have hle_pt : ∀ r ∈ Icc M (2 * M), F r ≤ C * R ^ 2 / M ^ 2 := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le hM_pos hr.1
      have hRδ_lt_r : R + δ < r := lt_of_lt_of_le hRδ_lt_M hr.1
      have hev : ψ =ᶠ[𝓝 r] fun s => (R / s) * η₂ s := by
        filter_upwards [Ioi_mem_nhds hRδ_lt_r] with s hs
        dsimp [ψ]
        rw [hη₁_one s hs.le]
        ring
      have hd_div : HasDerivAt (fun s : ℝ => R / s) (-R / r ^ 2) r := by
        have h0 := (hasDerivAt_const r R).div (hasDerivAt_id r) hr_pos.ne'
        have h1 := h0.congr_of_eventuallyEq
          (show (fun s : ℝ => R / s) =ᶠ[𝓝 r] _ from Eventually.of_forall fun s => by simp)
        convert h1 using 1
        simp only [id_eq]; ring
      have hd_η₂ : HasDerivAt η₂ (deriv η₂ r) r :=
        (hη₂_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd_prod : HasDerivAt (fun s : ℝ => (R / s) * η₂ s)
          ((-R / r ^ 2) * η₂ r + (R / r) * deriv η₂ r) r :=
        hd_div.mul hd_η₂
      have hderiv_eq : deriv ψ r = (-R / r ^ 2) * η₂ r + (R / r) * deriv η₂ r := by
        rw [hev.deriv_eq, hd_prod.deriv]
      have hterm1 : |(-R / r ^ 2) * η₂ r| ≤ R / M ^ 2 := by
        have h1 : |-R / r ^ 2| = R / r ^ 2 := by
          rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hR.le (sq_nonneg r))]
        rw [abs_mul, h1, abs_of_nonneg (hη₂_nonneg r)]
        calc (R / r ^ 2) * η₂ r ≤ (R / M ^ 2) * 1 := by
              refine mul_le_mul ?_ (hη₂_le_one r) (hη₂_nonneg r) (div_nonneg hR.le (sq_nonneg M))
              exact div_le_div_of_nonneg_left hR.le (sq_pos_of_pos hM_pos)
                (pow_le_pow_left₀ hM_pos.le hr.1 2)
          _ = R / M ^ 2 := mul_one _
      have hterm2 : |(R / r) * deriv η₂ r| ≤ K * R / M ^ 2 := by
        rw [abs_mul, abs_of_nonneg (div_nonneg hR.le hr_pos.le)]
        calc (R / r) * |deriv η₂ r| ≤ (R / M) * (K / M) :=
              mul_le_mul (div_le_div_of_nonneg_left hR.le hM_pos hr.1) (hη₂_deriv r)
                (abs_nonneg _) (div_nonneg hR.le hM_pos.le)
          _ = K * R / M ^ 2 := by rw [div_mul_div_comm, mul_comm R K, ← sq]
      have hderiv_le : |deriv ψ r| ≤ (K + 1) * R / M ^ 2 := by
        rw [hderiv_eq]
        calc |(-R / r ^ 2) * η₂ r + (R / r) * deriv η₂ r|
            ≤ |(-R / r ^ 2) * η₂ r| + |(R / r) * deriv η₂ r| := abs_add_le _ _
          _ ≤ R / M ^ 2 + K * R / M ^ 2 := add_le_add hterm1 hterm2
          _ = (K + 1) * R / M ^ 2 := by ring
      dsimp [F, C]
      calc r ^ 2 * (deriv ψ r) ^ 2
          = r ^ 2 * |deriv ψ r| ^ 2 := by rw [sq_abs]
        _ ≤ (2 * M) ^ 2 * ((K + 1) * R / M ^ 2) ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ hr_pos.le hr.2 2)
              (pow_le_pow_left₀ (abs_nonneg _) hderiv_le 2)
              (sq_nonneg _) (sq_nonneg _)
        _ = (4 * (K + 1) ^ 2 * R ^ 2 / M ^ 2) * (M ^ 2 / M ^ 2) := by ring
        _ = 4 * (K + 1) ^ 2 * R ^ 2 / M ^ 2 := by rw [div_self (pow_ne_zero 2 hM_pos.ne'), mul_one]
    have hmono : ∫ r in M..(2 * M), F r ≤ ∫ _ in M..(2 * M), (C * R ^ 2 / M ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith : M ≤ 2 * M)
        (hF_cont.intervalIntegrable M (2 * M)) (continuous_const.intervalIntegrable M (2 * M)) hle_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsimp : (2 * M - M) * (C * R ^ 2 / M ^ 2) = C * R ^ 2 / M := by
      rw [eq_div_iff hM_pos.ne']
      calc (2 * M - M) * (C * R ^ 2 / M ^ 2) * M
          = C * R ^ 2 * (M ^ 2 / M ^ 2) := by ring
        _ = C * R ^ 2 := by rw [div_self (pow_ne_zero 2 hM_pos.ne'), mul_one]
    linarith
  have hrad_bound : ∫ r in Ioi (0 : ℝ), F r ≤ δ * C + R + C * R ^ 2 / M := by
    rw [hIoi_eq, hsplit]
    linarith
  calc ∫ y, ‖fderiv ℝ φ₀ y‖ ^ 2
      ≤ ∫ y, (deriv ψ ‖y‖) ^ 2 := hmono_int
    _ = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), F r := hpolar
    _ ≤ 4 * Real.pi * (δ * C + R + C * R ^ 2 / M) :=
        mul_le_mul_of_nonneg_left hrad_bound (by positivity)
    _ = 4 * Real.pi * R + 4 * Real.pi * (δ * C) + 4 * Real.pi * (C * R ^ 2 / M) := by ring
    _ ≤ 4 * Real.pi * R + ε / 2 + ε / 2 := by linarith
    _ = 4 * Real.pi * R + ε := by ring

theorem prove_newtonCapacity_closedBall (x : E3) {R : ℝ} (hR : 0 < R) : newtonCapacity (Metric.closedBall x R) = R := by
  unfold newtonCapacity
  set S : Set ℝ := {c : ℝ | ∃ φ : E3 → ℝ, IsTest φ ∧ (∀ y, 0 ≤ φ y) ∧
    (∀ y ∈ Metric.closedBall x R, 1 ≤ φ y) ∧ c = ∫ y, ‖fderiv ℝ φ y‖ ^ 2}
  have hne : S.Nonempty := by
    obtain ⟨φ, hφ, h0, h1, _⟩ := ball_energy_upper x hR zero_lt_one
    exact ⟨∫ y, ‖fderiv ℝ φ y‖ ^ 2, φ, hφ, h0, h1, rfl⟩
  have hlb : ∀ c ∈ S, 4 * Real.pi * R ≤ c := by
    rintro c ⟨φ, hφ, _, h1, rfl⟩
    exact ball_energy_lower hφ hR h1
  have hbdd : BddBelow S := ⟨4 * Real.pi * R, hlb⟩
  have hsInf : sInf S = 4 * Real.pi * R := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨φ, hφ, h0, h1, hle⟩ := ball_energy_upper x hR hε
      exact le_trans (csInf_le hbdd ⟨φ, hφ, h0, h1, rfl⟩) hle
    · exact le_csInf hne hlb
  rw [hsInf]
  calc 1 / (4 * Real.pi) * (4 * Real.pi * R) = (4 * Real.pi) / (4 * Real.pi) * R := by ring
    _ = R := by rw [div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul]

end MagneticThreshold

end
