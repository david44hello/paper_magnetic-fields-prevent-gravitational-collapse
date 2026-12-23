/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Frozen
public import MagneticThreshold.Proofs.DiskPot
public import MagneticThreshold.Proofs.DiskFlux

/-! # Proposition 2: the disk and its field -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma disk_surface_pos {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    {ξ : E2} (hξ : ‖ξ‖ < a) :
    0 < diskSurface M a ξ := by
  have hsq : ‖ξ‖ ^ 2 < a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hξ)
      (add_pos_of_pos_of_nonneg ha (norm_nonneg ξ))]
  have hr : 0 < 1 - ‖ξ‖ ^ 2 / a ^ 2 :=
    sub_pos.mpr ((div_lt_one (sq_pos_of_pos ha)).2 hsq)
  unfold diskSurface
  exact mul_pos (by positivity) (Real.sqrt_pos.2 hr)

private lemma disk_unit_area : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

private lemma disk_mass {M a : ℝ} (ha : 0 < a) : ∫ ξ, diskSurface M a ξ = M := by
  have hpi := Real.pi_pos
  let C : ℝ := 3 * M / (2 * Real.pi * a ^ 2)
  have h1 : ∫ ξ, diskSurface M a ξ = 2 * (Real.pi * ∫ r in Ioi (0 : ℝ), r * (C * √(1 - r ^ 2 / a ^ 2))) := by
    have h2 := integral_fun_norm_addHaar (volume : Measure E2) (fun r : ℝ => C * √(1 - r ^ 2 / a ^ 2))
    rw [disk_unit_area] at h2
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h2
    exact h2
  have h3 : ∫ r in Ioi (0 : ℝ), r * (C * √(1 - r ^ 2 / a ^ 2)) = ∫ r in Ioc 0 a, r * (C * √(1 - r ^ 2 / a ^ 2)) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun r hr => hr.1) ?_
    rintro r ⟨hr, hn⟩
    have hr0 : (0 : ℝ) < r := hr
    have h4 : a < r := not_le.1 fun h => hn ⟨hr0, h⟩
    have h5 : 1 - r ^ 2 / a ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le h4.le 2
    rw [Real.sqrt_eq_zero_of_nonpos h5, mul_zero, mul_zero]
  have h6 : ∫ r in (0 : ℝ)..a, r * (C * √(1 - r ^ 2 / a ^ 2)) = C * a ^ 2 / 3 := by
    have hcont : Continuous fun r : ℝ => -(C * a ^ 2 / 3) * ((1 - r ^ 2 / a ^ 2) * √(1 - r ^ 2 / a ^ 2)) := by fun_prop
    have hder : ∀ r ∈ Ioo 0 a, HasDerivAt (fun r : ℝ => -(C * a ^ 2 / 3) * ((1 - r ^ 2 / a ^ 2) * √(1 - r ^ 2 / a ^ 2))) (r * (C * √(1 - r ^ 2 / a ^ 2))) r := by
      intro r hr
      have h7 : 0 < 1 - r ^ 2 / a ^ 2 := by
        rw [sub_pos, div_lt_one (by positivity)]
        exact pow_lt_pow_left₀ hr.2 hr.1.le two_ne_zero
      have h8 : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / a ^ 2) (-(2 * r / a ^ 2)) r := by
        have h9 := ((hasDerivAt_pow 2 r).div_const (a ^ 2)).const_sub 1
        simpa using h9
      have h10 := (h8.mul (h8.sqrt h7.ne')).const_mul (-(C * a ^ 2 / 3))
      convert! h10 using 1
      have h11 : 0 < √(1 - r ^ 2 / a ^ 2) := Real.sqrt_pos.2 h7
      have h12 := Real.mul_self_sqrt h7.le
      generalize √(1 - r ^ 2 / a ^ 2) = s at h11 h12 ⊢
      rw [← h12]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont.continuousOn hder (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h13 : a ^ 2 / a ^ 2 = 1 := div_self (by positivity)
    simp [h13]
  rw [h1, h3, ← intervalIntegral.integral_of_le ha.le, h6]
  simp only [C]
  field_simp

/-- The integral of the kernel `(1 + |y|²)^(-3/2)` over the plane. -/
private lemma disk_kernel_plane : (Integrable fun y : E2 => (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹) ∧ ∫ y : E2, (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹ = 2 * Real.pi := by
  have hder : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => -(√(s ^ 2 + 1))⁻¹) (s * (√(s ^ 2 + 1) ^ 3)⁻¹) s := by
    intro s _
    have h5 : 0 < s ^ 2 + 1 := by positivity
    have h6 := (((((hasDerivAt_pow 2 s).add_const (1 : ℝ))).sqrt h5.ne').inv (Real.sqrt_pos.2 h5).ne').neg
    convert! h6 using 1
    have h7 : 0 < √(s ^ 2 + 1) := Real.sqrt_pos.2 h5
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  have hcont : ContinuousWithinAt (fun s : ℝ => -(√(s ^ 2 + 1))⁻¹) (Ici 0) 0 := by
    refine Continuous.continuousWithinAt (Continuous.neg (Continuous.inv₀ (by fun_prop) fun s => ?_))
    positivity
  have hlim : Tendsto (fun s : ℝ => -(√(s ^ 2 + 1))⁻¹) atTop (𝓝 0) := by
    have h7 : Tendsto (fun s : ℝ => s ^ 2 + 1) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using (Real.tendsto_sqrt_atTop.comp h7).inv_tendsto_atTop.neg
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s * (√(s ^ 2 + 1) ^ 3)⁻¹ := fun s hs => mul_nonneg (le_of_lt hs) (by positivity)
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hder hnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hnn hlim
  constructor
  · refine (integrable_fun_norm_addHaar (volume : Measure E2) (f := fun s => (√(s ^ 2 + 1) ^ 3)⁻¹)).2 ?_
    simpa using hint
  · rw [integral_fun_norm_addHaar (volume : Measure E2) (fun s => (√(s ^ 2 + 1) ^ 3)⁻¹), disk_unit_area]
    simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
    rw [hval]
    simp

/-- The vertical component of the field, as a mean of the surface density over the plane with the scale `|z|`. -/
private lemma disk_mag_vertical {G lam M a : ℝ} (hG : 0 < G) (ha : 0 < a) (ξ : E2) {z : ℝ} (hz : z ≠ 0) :
    diskMag G lam M a (overPoint ξ z) 2 = √G / lam * ∫ y : E2, diskSurface M a (ξ + |z| • y) * (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹ := by
  have hr : 0 < |z| := abs_pos.2 hz
  have hx : (overPoint ξ z) 2 ≠ 0 := hz
  let F : E2 → ℝ := fun w => diskSurface M a (ξ + w) * |z| * (√(‖w‖ ^ 2 + z ^ 2) ^ 3)⁻¹
  have h1 : ∫ y : E2, diskSurface M a (ξ + |z| • y) * (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹ = ∫ w, F w := by
    have h2 := Measure.integral_comp_smul (volume : Measure E2) F |z|
    have h3 : ∀ y : E2, F (|z| • y) = (|z| ^ 2)⁻¹ * (diskSurface M a (ξ + |z| • y) * (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹) := by
      intro y
      have h4 : √(‖|z| • y‖ ^ 2 + z ^ 2) = |z| * √(‖y‖ ^ 2 + 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_abs, mul_pow, sq_abs, ← mul_add_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      have h5 : 0 < √(‖y‖ ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
      simp only [F]
      rw [h4]
      field_simp
    simp only [h3] at h2
    rw [integral_const_mul, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (show 0 < (|z| ^ 2)⁻¹ by positivity), smul_eq_mul] at h2
    exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hr.ne')) h2
  have h6 : diskGrav G M a (overPoint ξ z) 2 = -G * (Real.sign z * ∫ w, F w) := by
    change (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) (diskGrav G M a (overPoint ξ z)) = _
    rw [diskGrav, map_smul, ← ContinuousLinearMap.integral_comp_comm _ (disk_kernel_integrable ha hx).2, ← integral_add_left_eq_self _ ξ, smul_eq_mul, ← integral_const_mul (Real.sign z)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have h7 : (overPoint ξ z - overPoint (ξ + w) 0) 2 = z := (disk_coord _ _).2.2
    have h8 : Real.sign z * |z| = z := by
      rcases lt_or_gt_of_ne hz with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]
    simp only [map_smul, smul_eq_mul]
    change _ * (overPoint ξ z - overPoint (ξ + w) 0) 2 = _
    rw [h7, disk_norm, sub_add_cancel_left, norm_neg]
    simp only [F]
    nth_rewrite 2 [← h8]
    ring
  have h9 : diskMag G lam M a (overPoint ξ z) 2 = -(Real.sign z / (√G * lam)) * diskGrav G M a (overPoint ξ z) 2 := rfl
  have h10 : Real.sign z * Real.sign z = 1 := by
    rcases lt_or_gt_of_ne hz with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have hsG : 0 < √G := Real.sqrt_pos.2 hG
  have h11 : G / (√G * lam) = √G / lam := by
    nth_rewrite 1 [← Real.mul_self_sqrt hG.le]
    rw [mul_div_mul_left _ _ hsG.ne']
  rw [h9, h6, h1, ← h11]
  linear_combination (G / (√G * lam) * ∫ w, F w) * h10

private lemma disk_mass_trace_analytic {G lam M a : ℝ}
    (hG : 0 < G) (hM : 0 < M) (ha : 0 < a) :
    ∫ ξ, diskSurface M a ξ = M ∧
    ∀ ξ : E2, Tendsto
      (fun z : ℝ => diskMag G lam M a (overPoint ξ z) 2)
      (𝓝[≠] 0)
      (𝓝 (2 * Real.pi * √G * diskSurface M a ξ / lam)) := by
  refine ⟨disk_mass ha, fun ξ => ?_⟩
  obtain ⟨hk, hk2⟩ := disk_kernel_plane
  have hς := diskSurface_continuous M a
  have h1 : ContinuousAt (fun z : ℝ => ∫ y : E2, diskSurface M a (ξ + |z| • y) * (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹) 0 := by
    have hkc : Continuous fun y : E2 => (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹ := Continuous.inv₀ (by fun_prop) fun y => by positivity
    refine continuousAt_of_dominated (bound := fun y : E2 => 3 * M / (2 * Real.pi * a ^ 2) * (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹) ?_ ?_ (hk.const_mul _) ?_
    · exact Eventually.of_forall fun z => (Continuous.mul (by fun_prop) hkc).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (a := (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹) (by positivity)]
      exact mul_le_mul_of_nonneg_right (diskSurface_le hM _) (by positivity)
    · exact ae_of_all _ fun y => Continuous.continuousAt (by fun_prop)
  have h2 := (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).const_mul (√G / lam)
  have h3 : √G / lam * ∫ y : E2, diskSurface M a (ξ + |(0 : ℝ)| • y) * (√(‖y‖ ^ 2 + 1) ^ 3)⁻¹ = 2 * Real.pi * √G * diskSurface M a ξ / lam := by
    simp only [abs_zero, zero_smul, add_zero]
    rw [integral_const_mul, hk2]
    ring
  rw [h3] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (disk_mag_vertical hG ha ξ hz).symm

theorem prove_disk_load {G lam M a : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M) (ha : 0 < a) :
    ∫ ξ, diskSurface M a ξ = M ∧
    (∀ ξ : E2, Tendsto (fun z : ℝ => diskMag G lam M a (overPoint ξ z) 2) (𝓝[≠] 0) (𝓝 (2 * Real.pi * √G * diskSurface M a ξ / lam))) ∧
    ∀ ξ : E2, ‖ξ‖ < a → diskSurface M a ξ / (2 * Real.pi * √G * diskSurface M a ξ / lam) = lam * muCrit G := by
  obtain ⟨hmass, htrace⟩ := disk_mass_trace_analytic (lam := lam) hG hM ha
  refine ⟨hmass, htrace, ?_⟩
  intro ξ hξ
  have hσ : diskSurface M a ξ ≠ 0 :=
    ne_of_gt (disk_surface_pos hM ha hξ)
  have hsqrt : √G ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hG)
  unfold muCrit
  field_simp [hσ, hsqrt, Real.pi_ne_zero, ne_of_gt hlam]

private lemma disk_surface_scaling {M a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (ξ : E2) :
    diskSurface M a' ((a' / a) • ξ) =
      (a / a') ^ 2 * diskSurface M a ξ := by
  have harg :
      1 - ‖(a' / a) • ξ‖ ^ 2 / a' ^ 2 =
        1 - ‖ξ‖ ^ 2 / a ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha' ha)]
    field_simp [ne_of_gt ha, ne_of_gt ha']
  unfold diskSurface
  rw [harg]
  field_simp [ne_of_gt ha, ne_of_gt ha']

private lemma disk_scale_fderiv (s : ℝ) (x : E3) :
    fderiv ℝ (fun y : E3 => s • y) x =
      s • ContinuousLinearMap.id ℝ E3 := by
  exact ((hasFDerivAt_id x).const_smul s).fderiv

private lemma disk_scale_det (s : ℝ) (x : E3) :
    (fderiv ℝ (fun y : E3 => s • y) x).det = s ^ 3 := by
  rw [disk_scale_fderiv]
  change LinearMap.det (s • (LinearMap.id : E3 →ₗ[ℝ] E3)) = s ^ 3
  simp [LinearMap.det_smul, E3]

private lemma disk_scale_deformation {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    IsDeformation (fun x : E3 => (a' / a) • x)
      (fun x => (a / a') • x) := by
  constructor
  · exact ⟨_, ((a' / a) • ContinuousLinearMap.id ℝ E3).lipschitzWith⟩
  · exact ⟨_, ((a / a') • ContinuousLinearMap.id ℝ E3).lipschitzWith⟩
  · intro x
    change (a / a') • ((a' / a) • x) = x
    rw [smul_smul]
    have hc : a / a' * (a' / a) = 1 := by
      field_simp [ne_of_gt ha, ne_of_gt ha']
    rw [hc, one_smul]
  · intro x
    change (a' / a) • ((a / a') • x) = x
    rw [smul_smul]
    have hc : a' / a * (a / a') = 1 := by
      field_simp [ne_of_gt ha, ne_of_gt ha']
    rw [hc, one_smul]
  · filter_upwards [] with x
    rw [disk_scale_det]
    exact pow_pos (div_pos ha' ha) 3

private lemma disk_sign_pos {z : ℝ} (hz : 0 < z) :
    Real.sign z = 1 := by
  first
  | exact Real.sign_eq_one_of_pos hz
  | exact Real.sign_of_pos hz
  | simp [Real.sign, hz, ne_of_gt hz, not_lt_of_ge (le_of_lt hz)]

private lemma disk_sign_neg {z : ℝ} (hz : z < 0) :
    Real.sign z = -1 := by
  first
  | exact Real.sign_eq_neg_one_of_neg hz
  | exact Real.sign_of_neg hz
  | simp [Real.sign, hz, ne_of_lt hz, not_lt_of_ge (le_of_lt hz)]

private lemma disk_sign_pos_mul {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Real.sign (s * t) = Real.sign t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [disk_sign_neg (mul_neg_of_pos_of_neg hs ht), disk_sign_neg ht]
  · subst t
    simp only [mul_zero]
  · rw [disk_sign_pos (mul_pos hs ht), disk_sign_pos ht]

private lemma disk_grav_scaling_analytic (G M : ℝ) {a a' : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (x : E3) :
    diskGrav G M a' ((a' / a) • x) =
      (a / a') ^ 2 • diskGrav G M a x := by
  have hs : 0 < a' / a := div_pos ha' ha
  let F : E2 → E3 := fun η => (diskSurface M a' η / ‖(a' / a) • x - overPoint η 0‖ ^ 3) • ((a' / a) • x - overPoint η 0)
  have h1 : ∀ η : E2, F ((a' / a) • η) = ((a / a') ^ 4) • ((diskSurface M a η / ‖x - overPoint η 0‖ ^ 3) • (x - overPoint η 0)) := by
    intro η
    have h2 : (a' / a) • x - overPoint ((a' / a) • η) 0 = (a' / a) • (x - overPoint η 0) := by
      ext j
      fin_cases j <;> simp [overPoint, mul_sub]
    simp only [F]
    rw [h2, disk_surface_scaling ha ha', norm_smul, Real.norm_of_nonneg hs.le, smul_smul, smul_smul]
    congr 1
    rw [mul_pow]
    rcases eq_or_ne ‖x - overPoint η 0‖ 0 with h3 | h3
    · simp [h3]
    · field_simp
  have h4 := Measure.integral_comp_smul (volume : Measure E2) F (a' / a)
  simp only [h1] at h4
  rw [integral_smul, finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity)] at h4
  have h5 : ∫ η, F η = (a / a') ^ 2 • ∫ η : E2, (diskSurface M a η / ‖x - overPoint η 0‖ ^ 3) • (x - overPoint η 0) := by
    have h6 : ∫ η, F η = (a' / a) ^ 2 • (((a' / a) ^ 2)⁻¹ • ∫ η, F η) := by
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [h6, ← h4, smul_smul]
    congr 1
    field_simp
  change -G • ∫ η, F η = _
  rw [h5, diskGrav, smul_comm]

private lemma disk_mag_scaling (G lam M : ℝ) {a a' : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (x : E3) :
    diskMag G lam M a' ((a' / a) • x) =
      (a / a') ^ 2 • diskMag G lam M a x := by
  have hs :
      Real.sign (((a' / a) • x) 2) = Real.sign (x 2) := by
    change Real.sign ((a' / a) * x 2) = Real.sign (x 2)
    exact disk_sign_pos_mul (div_pos ha' ha) (x 2)
  unfold diskMag
  rw [hs, disk_grav_scaling_analytic G M ha ha' x]
  exact smul_comm _ _ _

theorem prove_disk_scaling {G lam M a a' : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M) (ha : 0 < a) (ha' : 0 < a') :
    IsDeformation (fun x : E3 => (a' / a) • x) (fun x => (a / a') • x) ∧
    CarriesField (fun x : E3 => (a' / a) • x) (diskMag G lam M a) (diskMag G lam M a') ∧
    ∀ ξ : E2, diskSurface M a' ((a' / a) • ξ) = (a / a') ^ 2 * diskSurface M a ξ := by
  refine ⟨disk_scale_deformation ha ha', ?_, ?_⟩
  · unfold CarriesField
    filter_upwards [] with x
    rw [disk_mag_scaling G lam M ha ha' x, disk_scale_det, disk_scale_fderiv]
    change (a / a') ^ 2 • diskMag G lam M a x =
      ((a' / a) ^ 3)⁻¹ • ((a' / a) • diskMag G lam M a x)
    rw [smul_smul]
    congr 1 <;> field_simp [ne_of_gt ha, ne_of_gt ha']
  · exact disk_surface_scaling ha ha'

private lemma disk_grav_mul (G M a : ℝ) (x : E3) :
    diskGrav G M a x = G • diskGrav 1 M a x := by
  simp only [diskGrav, neg_smul, one_smul, smul_neg]

/-- The field of the disk has no divergence, also across the plane, and off the plane it is a gradient, so it has no curl and exerts no force on the medium. -/
theorem prove_disk_field {G lam M a : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M) (ha : 0 < a) :
    HasWeakDiv (diskMag G lam M a) 0 ∧
    ∀ x : E3, x 2 ≠ 0 → ∃ f : E3 → ℝ, ∀ᶠ y in 𝓝 x, HasGradientAt f (diskMag G lam M a y) y := by
  refine ⟨diskMag_weakDiv G lam ha, fun x hx => ?_⟩
  let c : ℝ := -(Real.sign (x 2) / (√G * lam)) * G
  refine ⟨fun y => c * diskPhi M a y, ?_⟩
  have h2 : Continuous fun y : E3 => y 2 := by fun_prop
  have h1 : ∀ᶠ y : E3 in 𝓝 x, y 2 ≠ 0 ∧ Real.sign (y 2) = Real.sign (x 2) := by
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [h2.continuousAt.eventually_lt continuousAt_const h] with y hy
      exact ⟨hy.ne, by rw [Real.sign_of_neg hy, Real.sign_of_neg h]⟩
    · filter_upwards [continuousAt_const.eventually_lt h2.continuousAt h] with y hy
      exact ⟨hy.ne', by rw [Real.sign_of_pos hy, Real.sign_of_pos h]⟩
  filter_upwards [h1] with y hy
  have h3 : diskMag G lam M a y = c • diskGrav 1 M a y := by
    rw [diskMag, hy.2, disk_grav_mul, smul_smul]
  rw [hasGradientAt_iff_hasFDerivAt, h3]
  have h4 := (hasFDerivAt_diskPhi (M := M) ha hy.1).const_mul c
  convert! h4 using 1
  ext v
  simp

private lemma disk_grav_coord_mul (G M a : ℝ) (x : E3) (j : Fin 3) :
    diskGrav G M a x j = G * diskGrav 1 M a x j := by
  rw [disk_grav_mul]
  rfl

private lemma disk_mag_above (G lam M a : ℝ) (ξ : E2)
    {z : ℝ} (hz : 0 < z) (j : Fin 3) :
    diskMag G lam M a (overPoint ξ z) j =
      -(1 / (√G * lam)) * diskGrav G M a (overPoint ξ z) j := by
  have hs : Real.sign ((overPoint ξ z) 2) = 1 := by
    simpa [overPoint] using disk_sign_pos hz
  unfold diskMag
  rw [hs]
  rfl

private lemma disk_mag_below (G lam M a : ℝ) (ξ : E2)
    {z : ℝ} (hz : z < 0) (j : Fin 3) :
    diskMag G lam M a (overPoint ξ z) j =
      (1 / (√G * lam)) * diskGrav G M a (overPoint ξ z) j := by
  have hs : Real.sign ((overPoint ξ z) 2) = -1 := by
    simpa [overPoint] using disk_sign_neg hz
  unfold diskMag
  rw [hs]
  change -((-1 : ℝ) / (√G * lam)) *
      diskGrav G M a (overPoint ξ z) j =
    (1 / (√G * lam)) * diskGrav G M a (overPoint ξ z) j
  ring

theorem prove_disk_force (hMac : MaclaurinDiskField) {G lam M a : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M) (ha : 0 < a) {ξ : E2} (hξ : ‖ξ‖ < a) (i : Fin 2) :
    Tendsto (fun z : ℝ => diskSurface M a ξ * diskGrav G M a (overPoint ξ z) (Fin.castSucc i) +
        diskMag G lam M a (overPoint ξ z) 2 / (4 * Real.pi) *
          (diskMag G lam M a (overPoint ξ z) (Fin.castSucc i) - diskMag G lam M a (overPoint ξ (-z)) (Fin.castSucc i)))
      (𝓝[>] 0) (𝓝 (diskSurface M a ξ * (-(diskRate G lam M) * ξ i / a ^ 3))) := by
  let σ : ℝ := diskSurface M a ξ
  let g : ℝ := G * (-(3 * Real.pi / 4) * M * ξ i / a ^ 3)
  let b : ℝ := 2 * Real.pi * √G * σ / lam
  let c : ℝ := 1 / (√G * lam)
  have hpositive : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z :=
    self_mem_nhdsWithin
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
    apply nhdsWithin_mono
    intro z hz
    change z ≠ 0
    exact ne_of_gt hz
  have hid : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun z : ℝ => -z) (𝓝[>] 0) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_zero] using hid.neg
    · filter_upwards [hpositive] with z hz
      change -z ≠ 0
      exact neg_ne_zero.mpr (ne_of_gt hz)
  have hcoord (z : ℝ) :
      diskGrav G M a (overPoint ξ z) (Fin.castSucc i) =
        G * diskGrav 1 M a (overPoint ξ z) (Fin.castSucc i) :=
    disk_grav_coord_mul G M a (overPoint ξ z) (Fin.castSucc i)
  have hgrav :
      Tendsto
        (fun z : ℝ => diskGrav G M a (overPoint ξ z) (Fin.castSucc i))
        (𝓝[≠] 0) (𝓝 g) := by
    simpa only [g, hcoord] using
      (hMac M a hM ha ξ hξ i).const_mul G
  have hgravp :
      Tendsto
        (fun z : ℝ => diskGrav G M a (overPoint ξ z) (Fin.castSucc i))
        (𝓝[>] 0) (𝓝 g) :=
    hgrav.mono_left hright
  have hgravn :
      Tendsto
        (fun z : ℝ => diskGrav G M a (overPoint ξ (-z)) (Fin.castSucc i))
        (𝓝[>] 0) (𝓝 g) :=
    hgrav.comp hneg
  have hmagp :
      Tendsto
        (fun z : ℝ => diskMag G lam M a (overPoint ξ z) (Fin.castSucc i))
        (𝓝[>] 0) (𝓝 (-c * g)) := by
    have heq :
        (fun z : ℝ => diskMag G lam M a (overPoint ξ z) (Fin.castSucc i))
          =ᶠ[𝓝[>] 0]
        (fun z : ℝ => (-c) *
          diskGrav G M a (overPoint ξ z) (Fin.castSucc i)) := by
      filter_upwards [hpositive] with z hz
      simpa only [c] using
        disk_mag_above G lam M a ξ hz (Fin.castSucc i)
    exact (tendsto_congr' heq).2 (hgravp.const_mul (-c))
  have hmagn :
      Tendsto
        (fun z : ℝ => diskMag G lam M a (overPoint ξ (-z)) (Fin.castSucc i))
        (𝓝[>] 0) (𝓝 (c * g)) := by
    have heq :
        (fun z : ℝ => diskMag G lam M a (overPoint ξ (-z)) (Fin.castSucc i))
          =ᶠ[𝓝[>] 0]
        (fun z : ℝ => c *
          diskGrav G M a (overPoint ξ (-z)) (Fin.castSucc i)) := by
      filter_upwards [hpositive] with z hz
      have hnz : -z < 0 := by linarith
      simpa only [c] using
        disk_mag_below G lam M a ξ hnz (Fin.castSucc i)
    exact (tendsto_congr' heq).2 (hgravn.const_mul c)
  have hvertical :
      Tendsto
        (fun z : ℝ => diskMag G lam M a (overPoint ξ z) 2)
        (𝓝[>] 0) (𝓝 b) := by
    exact ((prove_disk_load hG hlam hM ha).2.1 ξ).mono_left hright
  have htotal :=
    (hgravp.const_mul σ).add
      ((hvertical.div_const (4 * Real.pi)).mul (hmagp.sub hmagn))
  have hvalue :
      σ * g + b / (4 * Real.pi) * ((-c * g) - c * g) =
        σ * (-(diskRate G lam M) * ξ i / a ^ 3) := by
    dsimp [σ, g, b, c, diskRate]
    field_simp [ne_of_gt ha, ne_of_gt hlam,
      ne_of_gt (Real.sqrt_pos.2 hG), Real.pi_ne_zero]
    ring
  rw [hvalue] at htotal
  exact htotal

end MagneticThreshold

end
