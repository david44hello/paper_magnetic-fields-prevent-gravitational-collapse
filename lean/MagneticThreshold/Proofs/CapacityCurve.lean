/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Energy

/-! # A curve of finite length has capacity zero -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Pointwise

noncomputable section

namespace MagneticThreshold

/-- Smooth truncation `t ↦ 2 m tanh(t / (2 m)) = 2 m (1 - 2 / (e^(t/m) + 1))`. -/
private def truncFun (m t : ℝ) : ℝ :=
  2 * m * (1 - 2 / (Real.exp (t / m) + 1))

private theorem truncFun_contDiff {m : ℝ} (hm : 0 < m) : ContDiff ℝ ∞ (truncFun m) := by
  have hdiv : ContDiff ℝ ∞ (fun t : ℝ => t / m) :=
    contDiff_id.div contDiff_const (fun _ => hm.ne')
  have hexp : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (t / m) + 1) :=
    (Real.contDiff_exp.comp hdiv).add contDiff_const
  have hq : ContDiff ℝ ∞ (fun t : ℝ => 2 / (Real.exp (t / m) + 1)) :=
    contDiff_const.div hexp (fun t => ne_of_gt (by positivity))
  exact contDiff_const.mul (contDiff_const.sub hq)

private theorem truncFun_hasDerivAt {m : ℝ} (hm : 0 < m) (t : ℝ) :
    HasDerivAt (truncFun m) (4 * Real.exp (t / m) / (Real.exp (t / m) + 1) ^ 2) t := by
  have h1 : HasDerivAt (fun x : ℝ => x / m) (1 / m) t := (hasDerivAt_id t).div_const m
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (x / m) + 1) (Real.exp (t / m) * (1 / m)) t :=
    h1.exp.add_const 1
  have h3 : HasDerivAt (fun x : ℝ => 2 / (Real.exp (x / m) + 1))
      ((0 * (Real.exp (t / m) + 1) - 2 * (Real.exp (t / m) * (1 / m))) /
        (Real.exp (t / m) + 1) ^ 2) t :=
    (hasDerivAt_const t (2 : ℝ)).div h2 (ne_of_gt (by positivity))
  have h4 := ((hasDerivAt_const t (1 : ℝ)).sub h3).const_mul (2 * m)
  have hfun : (fun y : ℝ => 2 * m * ((fun _ : ℝ => (1 : ℝ)) - fun x => 2 / (Real.exp (x / m) + 1)) y) =
      truncFun m := by
    ext y
    simp [truncFun]
  have hderiv :
      2 * m * (0 - (0 * (Real.exp (t / m) + 1) - 2 * (Real.exp (t / m) * (1 / m))) /
        (Real.exp (t / m) + 1) ^ 2) =
      4 * Real.exp (t / m) / (Real.exp (t / m) + 1) ^ 2 := by
    set e := Real.exp (t / m)
    have he : 0 < e := Real.exp_pos (t / m)
    have hne : e + 1 ≠ 0 := by linarith
    field_simp [hm.ne', hne]
    ring
  rwa [hfun, hderiv] at h4

private theorem truncFun_deriv_bounds {m : ℝ} (hm : 0 < m) (t : ℝ) :
    0 ≤ deriv (truncFun m) t ∧ deriv (truncFun m) t ≤ 1 := by
  rw [(truncFun_hasDerivAt hm t).deriv]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (Real.exp (t / m) - 1)]

private theorem truncFun_nonneg {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ truncFun m t := by
  have h1 : (1 : ℝ) ≤ Real.exp (t / m) := Real.one_le_exp (div_nonneg ht hm.le)
  have h2 : 2 / (Real.exp (t / m) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact mul_nonneg (by positivity) (by linarith)

private theorem truncFun_le_self {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    truncFun m t ≤ t := by
  have hmono : Monotone (fun x : ℝ => x - truncFun m x) := by
    apply monotone_of_deriv_nonneg
    · intro x
      exact ((hasDerivAt_id x).sub (truncFun_hasDerivAt hm x)).differentiableAt
    · intro x
      have hd : deriv (fun y : ℝ => y - truncFun m y) x =
          1 - 4 * Real.exp (x / m) / (Real.exp (x / m) + 1) ^ 2 :=
        ((hasDerivAt_id x).sub (truncFun_hasDerivAt hm x)).deriv
      rw [hd]
      have hle := (truncFun_deriv_bounds hm x).2
      rw [(truncFun_hasDerivAt hm x).deriv] at hle
      linarith
  have h0 : (0 : ℝ) - truncFun m 0 = 0 := by
    unfold truncFun
    have h1 : (1 : ℝ) - 2 / (1 + 1) = 0 := by norm_num
    rw [zero_div, Real.exp_zero, h1]
    ring
  have hle := hmono ht
  linarith

private theorem truncFun_le_two_mul {m : ℝ} (hm : 0 < m) (t : ℝ) :
    truncFun m t ≤ 2 * m := by
  have hq : 0 ≤ 2 / (Real.exp (t / m) + 1) := by positivity
  unfold truncFun
  nlinarith

private theorem truncFun_ge_of_two_mul_le {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 2 * m ≤ t) :
    m ≤ truncFun m t := by
  have hdiv : 2 ≤ t / m := (le_div_iff₀ hm).mpr ht
  have hexp : 3 ≤ Real.exp (t / m) := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr hdiv)
  have hq : 2 / (Real.exp (t / m) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold truncFun
  nlinarith

private theorem fderiv_apply_gradient (u : E3 → ℝ) (x : E3) :
    fderiv ℝ u x (gradient u x) = ‖fderiv ℝ u x‖ ^ 2 := by
  have hg : InnerProductSpace.toDual ℝ E3 (gradient u x) = fderiv ℝ u x := by
    simp [gradient]
  have hinner : ∀ v : E3, fderiv ℝ u x v = ⟪gradient u x, v⟫ := by
    intro v
    first
    | (symm; simp [gradient]; done)
    | (rw [← hg]; generalize gradient u x = y; first | rfl | (simp; done))
  calc fderiv ℝ u x (gradient u x)
      = ⟪gradient u x, gradient u x⟫ := hinner _
    _ = ‖gradient u x‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = ‖fderiv ℝ u x‖ ^ 2 := by rw [← hg, LinearIsometryEquiv.norm_map]

private theorem norm_gradient_eq_norm_fderiv (u : E3 → ℝ) (x : E3) :
    ‖gradient u x‖ = ‖fderiv ℝ u x‖ := by
  have hg : InnerProductSpace.toDual ℝ E3 (gradient u x) = fderiv ℝ u x := by
    simp [gradient]
  rw [← hg, LinearIsometryEquiv.norm_map]

private theorem volume_closedBall_scale {R : ℝ} (hR : 0 < R) :
    (volume (Metric.closedBall (0 : E3) R)).toReal =
      R ^ 3 * (volume (Metric.closedBall (0 : E3) 1)).toReal := by
  have hset : Metric.closedBall (0 : E3) R = R • Metric.closedBall (0 : E3) 1 := by
    ext y
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hy
      refine ⟨R⁻¹ • y, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        calc R⁻¹ * ‖y‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hy (inv_pos.mpr hR).le
          _ = 1 := inv_mul_cancel₀ hR.ne'
      · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      calc R * ‖z‖ ≤ R * 1 := mul_le_mul_of_nonneg_left hz hR.le
        _ = R := mul_one R
  have hfr : Module.finrank ℝ E3 = 3 := by simp [E3]
  rw [hset, Measure.addHaar_smul, hfr, ENNReal.toReal_mul]
  simp [abs_of_pos hR, abs_of_pos (pow_pos hR 3), ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (pow_nonneg hR.le 3)]

private theorem harmonic_lower (k : ℕ) :
    (k : ℝ) / 8 ≤ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((j : ℝ) + 4) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add]
    have htail : (1 : ℝ) / 8 ≤
        ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + j : ℕ) : ℝ) + 4) := by
      calc (1 : ℝ) / 8
          = ∑ _j ∈ Finset.range (2 ^ k), (1 : ℝ) / (8 * (2 : ℝ) ^ k) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + j : ℕ) : ℝ) + 4) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_range] at hj
            have hj' : (j : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hj.le
            have h2k' : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
            rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
            apply one_div_le_one_div_of_le (by positivity)
            linarith
    push_cast at htail ⊢
    linarith

private theorem exists_smooth_bump {r : ℝ} (hr : 0 < r) :
    ∃ η : E3 → ℝ, IsTest η ∧ (∀ x, 0 ≤ η x) ∧ ∫ x, η x = 1 ∧ ∀ x, r ≤ ‖x‖ → η x = 0 := by
  let b : ContDiffBump (0 : E3) := ⟨r / 2, r, by positivity, by linarith⟩
  have hb_smooth : ContDiff ℝ ∞ b := b.contDiff
  have hb_int : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hvol_pos : 0 < (volume (Metric.closedBall (0 : E3) (r / 2))).toReal := by
    apply ENNReal.toReal_pos
    · exact ((Metric.measure_ball_pos volume (0 : E3) (by positivity)).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
    · exact measure_closedBall_lt_top.ne
  have hI_pos : 0 < ∫ y, b y := by
    have h1 : ∫ y in Metric.closedBall (0 : E3) (r / 2), b y ≤ ∫ y, b y :=
      setIntegral_le_integral hb_int (Eventually.of_forall fun _ => b.nonneg)
    have h2 : ∫ y in Metric.closedBall (0 : E3) (r / 2), b y =
        (volume (Metric.closedBall (0 : E3) (r / 2))).toReal := by
      have heq : EqOn (b : E3 → ℝ) (fun _ => (1 : ℝ)) (Metric.closedBall (0 : E3) (r / 2)) :=
        fun y hy => b.one_of_mem_closedBall hy
      rw [setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet heq]
      simp [setIntegral_const, Measure.real]
    linarith
  refine ⟨fun x => (∫ y, b y)⁻¹ * b x, ⟨contDiff_const.mul hb_smooth, b.hasCompactSupport.mul_left⟩,
    fun x => mul_nonneg (inv_nonneg.mpr hI_pos.le) b.nonneg, ?_, ?_⟩
  · rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  · intro x hx
    have h0 : b x = 0 := b.zero_of_le_dist (by simpa [dist_zero_right] using hx)
    dsimp only
    rw [h0, mul_zero]

private theorem integrableOn_inv_norm_closedBall :
    IntegrableOn (fun z : E3 => (‖z‖ : ℝ)⁻¹) (Metric.closedBall 0 (1 / 2)) volume := by
  let ρ₀ : E3 → ℝ := (Metric.closedBall (0 : E3) 1).indicator (fun _ => (1 : ℝ))
  have hρ₀ : Integrable ρ₀ :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E3) 1))
  have hae := (grav_integrable 1 hρ₀).1
  have hpos : volume (Metric.ball (0 : E3) (1 / 2)) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : E3) (by norm_num)).ne'
  have hex : ∃ x₀ ∈ Metric.ball (0 : E3) (1 / 2), Integrable fun y => ρ₀ y / ‖x₀ - y‖ := by
    by_contra h
    push_neg at h
    exact hpos (measure_mono_null (fun x hx => h x hx) (ae_iff.mp hae))
  obtain ⟨x₀, hx₀, hint⟩ := hex
  have hsub : Integrable fun z : E3 => ρ₀ (x₀ - z) / ‖x₀ - (x₀ - z)‖ := hint.comp_sub_left x₀
  apply hsub.integrableOn.congr
  apply ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hx₀
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hmem : x₀ - z ∈ Metric.closedBall (0 : E3) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖x₀ - z‖ ≤ ‖x₀‖ + ‖z‖ := norm_sub_le x₀ z
    linarith
  simp [ρ₀, hmem, sub_sub_cancel]

private theorem integrable_div_norm {f : E3 → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (x : E3) : Integrable fun y : E3 => f y / ‖x - y‖ := by
  have hmain : Integrable fun z : E3 => f (x - z) / ‖z‖ := by
    have hm : AEStronglyMeasurable (fun z : E3 => f (x - z) / ‖z‖) volume :=
      ((hf_cont.comp (continuous_const.sub continuous_id)).measurable.div
        continuous_norm.measurable).aestronglyMeasurable
    obtain ⟨M₀, hM₀⟩ := hf_supp.exists_bound_of_continuousOn hf_cont.continuousOn
    let M : ℝ := max M₀ 0
    have hM_bound : ∀ y, ‖f y‖ ≤ M := by
      intro y
      by_cases hy : y ∈ tsupport f
      · exact (hM₀ y hy).trans (le_max_left _ _)
      · have h0 : f y = 0 := by
          by_contra hne
          exact hy (subset_tsupport f hne)
        rw [h0, norm_zero]
        exact le_max_right _ _
    let s : Set E3 := Metric.closedBall 0 (1 / 2)
    have h_on_s : IntegrableOn (fun z : E3 => f (x - z) / ‖z‖) s := by
      apply (integrableOn_inv_norm_closedBall.const_mul M).mono' hm.restrict
      apply ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet
      intro z _
      rw [norm_div, norm_norm, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hM_bound (x - z)) (inv_nonneg.mpr (norm_nonneg z))
    have h_on_sc : IntegrableOn (fun z : E3 => f (x - z) / ‖z‖) sᶜ := by
      have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
      apply ((((hf_int.comp_sub_left x).norm).const_mul (2 : ℝ)).integrableOn).mono' hm.restrict
      apply ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet.compl
      intro z hz
      simp only [s, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [norm_div, norm_norm, div_eq_mul_inv]
      have hinv : (‖z‖ : ℝ)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc ‖f (x - z)‖ * (‖z‖ : ℝ)⁻¹ ≤ ‖f (x - z)‖ * 2 :=
            mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        _ = 2 * ‖f (x - z)‖ := mul_comm _ _
    exact integrableOn_univ.mp (by rw [← union_compl_self s]; exact h_on_s.union h_on_sc)
  have hback := hmain.comp_sub_left x
  simpa only [sub_sub_cancel] using hback

private theorem exists_near_of_mem_cthickening {γ : ℝ → E3} {r : ℝ} (hr : 0 < r) {x : E3}
    (hx : x ∈ Metric.cthickening r (γ '' Icc 0 1)) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ‖x - γ s₀‖ ≤ 2 * r := by
  have h2 : x ∈ Metric.thickening (2 * r) (γ '' Icc 0 1) :=
    Metric.cthickening_subset_thickening' (δ₁ := r) (δ₂ := 2 * r)
      (by linarith) (by linarith) (γ '' Icc 0 1) hx
  rw [Metric.thickening_eq_biUnion_ball] at h2
  simp only [mem_iUnion, Metric.mem_ball, exists_prop] at h2
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hp⟩ := h2
  rw [dist_eq_norm] at hp
  exact ⟨s₀, hs₀, hp.le⟩

private theorem energy_bound_of_density {ρ : E3 → ℝ} (hρ_test : IsTest ρ)
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int1 : ∫ x, ρ x = 1)
    {m : ℝ} (hm : 0 < m) {R₀ : ℝ} (hR₀ : 0 < R₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : E3 → ℝ, IsTest φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∀ x, ‖x‖ ≤ R₀ → 2 * m ≤ newtonPot ρ x → 1 ≤ φ x) ∧
      ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ≤ 16 * Real.pi / m + δ := by
  let u : E3 → ℝ := newtonPot ρ
  obtain ⟨hu_smooth, _, ⟨C₀, hC₀⟩, hu_weak⟩ := newtonPot_test hρ_test
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hu_decay : ∀ x, |u x| ≤ C / (1 + ‖x‖) ∧ ‖fderiv ℝ u x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
    intro x
    have hx := hC₀ x
    exact ⟨hx.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
      hx.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hu_nonneg : ∀ x, 0 ≤ u x := fun x =>
    integral_nonneg fun y => div_nonneg (hρ_nonneg y) (norm_nonneg _)
  let bχ : ContDiffBump (0 : E3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbχ_smooth : ContDiff ℝ ∞ bχ := bχ.contDiff
  have hbχ_fderiv_zero : ∀ y : E3, 2 < ‖y‖ → fderiv ℝ bχ y = 0 := by
    intro y hy
    have hopen : IsOpen (Metric.closedBall (0 : E3) 2)ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hmem : y ∈ (Metric.closedBall (0 : E3) 2)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      exact hy
    have hev : (bχ : E3 → ℝ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hz
      exact bχ.zero_of_le_dist hz.le
    simp [hev.fderiv_eq]
  obtain ⟨Cχ₀, hCχ₀⟩ := (isCompact_closedBall (0 : E3) 2).exists_bound_of_continuousOn
    (hbχ_smooth.continuous_fderiv (by simp)).continuousOn
  let C_χ : ℝ := max Cχ₀ 0
  have hCχ_nonneg : 0 ≤ C_χ := le_max_right _ _
  have hbχ_bound : ∀ y : E3, ‖fderiv ℝ bχ y‖ ≤ C_χ := by
    intro y
    by_cases hy : y ∈ Metric.closedBall (0 : E3) 2
    · exact (hCχ₀ y hy).trans (le_max_left _ _)
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      rw [hbχ_fderiv_zero y hy, norm_zero]
      exact hCχ_nonneg
  let V₁ : ℝ := (volume (Metric.closedBall (0 : E3) 1)).toReal
  have hV₁ : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let A_err : ℝ := 16 * V₁ * (C ^ 2 * C_χ + C ^ 2 * C_χ ^ 2)
  have hA_err : 0 ≤ A_err := by positivity
  let R : ℝ := max R₀ (A_err / (m ^ 2 * δ) + 1)
  have hR₀_le : R₀ ≤ R := le_max_left _ _
  have hR_pos : 0 < R := hR₀.trans_le hR₀_le
  have hR_err : A_err / (m ^ 2 * R) ≤ δ := by
    have h1 : A_err / (m ^ 2 * δ) ≤ R := by linarith [le_max_right R₀ (A_err / (m ^ 2 * δ) + 1)]
    have h2 : A_err ≤ R * (m ^ 2 * δ) := (div_le_iff₀ (by positivity)).mp h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  let χ_R : E3 → ℝ := fun x => bχ (R⁻¹ • x)
  have hscale : ContDiff ℝ ∞ (fun x : E3 => R⁻¹ • x) := by
    have heq : ⇑(R⁻¹ • ContinuousLinearMap.id ℝ E3) = fun x => R⁻¹ • x := by
      ext x
      simp
    rw [← heq]
    exact (R⁻¹ • ContinuousLinearMap.id ℝ E3).contDiff
  have hχR_smooth : ContDiff ℝ ∞ χ_R := hbχ_smooth.comp hscale
  have hχR_one : ∀ x : E3, ‖x‖ ≤ R → χ_R x = 1 := by
    intro x hx
    apply bχ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR_pos)]
    calc R⁻¹ * ‖x‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hR_pos).le
      _ = 1 := inv_mul_cancel₀ hR_pos.ne'
  have hχR_zero : ∀ x : E3, 2 * R ≤ ‖x‖ → χ_R x = 0 := by
    intro x hx
    apply bχ.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    calc (2 : ℝ) = R⁻¹ * (2 * R) := by field_simp [hR_pos.ne']
      _ ≤ R⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hR_pos).le
  have hχR_fderiv : ∀ x : E3, fderiv ℝ χ_R x = R⁻¹ • fderiv ℝ bχ (R⁻¹ • x) := by
    intro x
    have h1 : HasFDerivAt (fun y : E3 => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have h2 : HasFDerivAt bχ (fderiv ℝ bχ (R⁻¹ • x)) (R⁻¹ • x) :=
      (hbχ_smooth.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt
    have h3 : fderiv ℝ χ_R x =
        (fderiv ℝ bχ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E3) :=
      (h2.comp x h1).fderiv
    rw [h3]
    ext v
    simp [map_smul]
  have hχR_fderiv_bound : ∀ x : E3, ‖fderiv ℝ χ_R x‖ ≤ C_χ / R := by
    intro x
    rw [hχR_fderiv x, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hbχ_bound (R⁻¹ • x)) (inv_pos.mpr hR_pos).le
  have hχR_fderiv_near : ∀ x : E3, ‖x‖ < R → fderiv ℝ χ_R x = 0 := by
    intro x hx
    have hmem : x ∈ Metric.ball (0 : E3) R := by rwa [Metric.mem_ball, dist_zero_right]
    have hev : χ_R =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hχR_one z hz.le
    simp [hev.fderiv_eq]
  have hχR_fderiv_far : ∀ x : E3, 2 * R < ‖x‖ → fderiv ℝ χ_R x = 0 := by
    intro x hx
    have hopen : IsOpen (Metric.closedBall (0 : E3) (2 * R))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hmem : x ∈ (Metric.closedBall (0 : E3) (2 * R))ᶜ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      exact hx
    have hev : χ_R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hmem] with z hz
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hχR_zero z hz.le
    simp [hev.fderiv_eq]
  let ψ : E3 → ℝ := fun x => χ_R x * truncFun m (u x)
  have hψ_smooth : ContDiff ℝ ∞ ψ := hχR_smooth.mul ((truncFun_contDiff hm).comp hu_smooth)
  have hψ_zero_far : ∀ x : E3, x ∉ Metric.closedBall (0 : E3) (2 * R) → ψ x = 0 := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp [ψ, hχR_zero x hx.le]
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * R))
      (fun x hx => by by_contra h; exact hx (hψ_zero_far x h))
  have hψ_test : IsTest ψ := ⟨hψ_smooth, hψ_supp⟩
  have hψ_fderiv_far : ∀ x : E3, x ∉ Metric.closedBall (0 : E3) (2 * R) → fderiv ℝ ψ x = 0 := by
    intro x hx
    have hopen : IsOpen (Metric.closedBall (0 : E3) (2 * R))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hev : ψ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      exact hψ_zero_far z hz
    simp [hev.fderiv_eq]
  have hψ_fderiv : ∀ x : E3, fderiv ℝ ψ x =
      (χ_R x * deriv (truncFun m) (u x)) • fderiv ℝ u x +
        truncFun m (u x) • fderiv ℝ χ_R x := by
    intro x
    have h1 : HasFDerivAt χ_R (fderiv ℝ χ_R x) x :=
      (hχR_smooth.differentiable (by simp) x).hasFDerivAt
    have hu1 : HasFDerivAt u (fderiv ℝ u x) x :=
      (hu_smooth.differentiable (by simp) x).hasFDerivAt
    have hT1 : HasDerivAt (truncFun m) (deriv (truncFun m) (u x)) (u x) :=
      (truncFun_hasDerivAt hm (u x)).differentiableAt.hasDerivAt
    have h2 := hT1.hasFDerivAt.comp x hu1
    have h3 := h1.mul h2
    have hψ_eq : χ_R * (truncFun m ∘ u) = ψ := rfl
    rw [← hψ_eq, h3.fderiv]
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring
  let E : E3 → ℝ := fun x =>
    |truncFun m (u x)| * ‖fderiv ℝ χ_R x‖ * ‖fderiv ℝ u x‖ +
      (truncFun m (u x)) ^ 2 * ‖fderiv ℝ χ_R x‖ ^ 2
  have hpt : ∀ x : E3, ‖fderiv ℝ ψ x‖ ^ 2 ≤ 2 * fderiv ℝ ψ x (gradient u x) + 2 * E x := by
    intro x
    set a := χ_R x * deriv (truncFun m) (u x)
    set b := truncFun m (u x)
    have ha0 : 0 ≤ a := mul_nonneg bχ.nonneg (truncFun_deriv_bounds hm (u x)).1
    have ha1 : a ≤ 1 := by
      have h0 : 0 ≤ χ_R x := bχ.nonneg
      have h1 : χ_R x ≤ 1 := bχ.le_one
      have h2 : deriv (truncFun m) (u x) ≤ 1 := (truncFun_deriv_bounds hm (u x)).2
      nlinarith [h0, (truncFun_deriv_bounds hm (u x)).1]
    have ha_sq : a ^ 2 ≤ a := by nlinarith
    have hnorm : ‖fderiv ℝ ψ x‖ ≤ a * ‖fderiv ℝ u x‖ + |b| * ‖fderiv ℝ χ_R x‖ := by
      rw [hψ_fderiv x]
      calc ‖a • fderiv ℝ u x + b • fderiv ℝ χ_R x‖
          ≤ ‖a • fderiv ℝ u x‖ + ‖b • fderiv ℝ χ_R x‖ := norm_add_le _ _
        _ = a * ‖fderiv ℝ u x‖ + |b| * ‖fderiv ℝ χ_R x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha0]
    have hsq : ‖fderiv ℝ ψ x‖ ^ 2 ≤
        2 * (a ^ 2 * ‖fderiv ℝ u x‖ ^ 2) + 2 * (b ^ 2 * ‖fderiv ℝ χ_R x‖ ^ 2) := by
      have h1 : ‖fderiv ℝ ψ x‖ ^ 2 ≤ (a * ‖fderiv ℝ u x‖ + |b| * ‖fderiv ℝ χ_R x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : (a * ‖fderiv ℝ u x‖ + |b| * ‖fderiv ℝ χ_R x‖) ^ 2 ≤
          2 * (a * ‖fderiv ℝ u x‖) ^ 2 + 2 * (|b| * ‖fderiv ℝ χ_R x‖) ^ 2 := by
        nlinarith [sq_nonneg (a * ‖fderiv ℝ u x‖ - |b| * ‖fderiv ℝ χ_R x‖)]
      have h3 : (|b| * ‖fderiv ℝ χ_R x‖) ^ 2 = b ^ 2 * ‖fderiv ℝ χ_R x‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      have h4 : (a * ‖fderiv ℝ u x‖) ^ 2 = a ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := mul_pow _ _ _
      linarith
    have hpair : fderiv ℝ ψ x (gradient u x) =
        a * ‖fderiv ℝ u x‖ ^ 2 + b * fderiv ℝ χ_R x (gradient u x) := by
      rw [hψ_fderiv x]
      dsimp only [a, b]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
        fderiv_apply_gradient]
    have hcross : -(b * fderiv ℝ χ_R x (gradient u x)) ≤
        |b| * ‖fderiv ℝ χ_R x‖ * ‖fderiv ℝ u x‖ := by
      calc -(b * fderiv ℝ χ_R x (gradient u x))
          ≤ |b * fderiv ℝ χ_R x (gradient u x)| := neg_le_abs _
        _ = |b| * ‖fderiv ℝ χ_R x (gradient u x)‖ := by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ |b| * (‖fderiv ℝ χ_R x‖ * ‖gradient u x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
        _ = |b| * ‖fderiv ℝ χ_R x‖ * ‖fderiv ℝ u x‖ := by
            rw [norm_gradient_eq_norm_fderiv, mul_assoc]
    have ha_term : a ^ 2 * ‖fderiv ℝ u x‖ ^ 2 ≤ a * ‖fderiv ℝ u x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right ha_sq (sq_nonneg _)
    dsimp only [E]
    dsimp only [b] at hsq hpair hcross
    linarith
  have hf₁_int : Integrable (fun x : E3 => ‖fderiv ℝ ψ x‖ ^ 2) := by
    apply (((hψ_smooth.continuous_fderiv (by simp)).norm).pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * R))
    intro x hx
    by_contra h
    exact hx (by simp [hψ_fderiv_far x h])
  have hf₂_int : Integrable (fun x : E3 => fderiv ℝ ψ x (gradient u x)) := by
    have hgrad_cont : Continuous (gradient u) :=
      (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hu_smooth.continuous_fderiv (by simp))
    apply ((hψ_smooth.continuous_fderiv (by simp)).clm_apply hgrad_cont).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * R))
    intro x hx
    by_contra h
    exact hx (by simp [hψ_fderiv_far x h])
  have hE_zero_far : ∀ x : E3, x ∉ Metric.closedBall (0 : E3) (2 * R) → E x = 0 := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp [E, hχR_fderiv_far x hx]
  have hE_int : Integrable E := by
    have hTu_cont : Continuous (fun x : E3 => truncFun m (u x)) :=
      (truncFun_contDiff hm).continuous.comp hu_smooth.continuous
    have hE_cont : Continuous E :=
      ((hTu_cont.abs.mul (hχR_smooth.continuous_fderiv (by simp)).norm).mul
        (hu_smooth.continuous_fderiv (by simp)).norm).add
        ((hTu_cont.pow 2).mul ((hχR_smooth.continuous_fderiv (by simp)).norm.pow 2))
    apply hE_cont.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (2 * R))
    intro x hx
    by_contra h
    exact hx (hE_zero_far x h)
  have hE_bound : ∀ x : E3, E x ≤ (C ^ 2 * C_χ + C ^ 2 * C_χ ^ 2) / R ^ 4 := by
    intro x
    by_cases hx : ‖x‖ < R
    · simp only [E, hχR_fderiv_near x hx, norm_zero, mul_zero, zero_mul, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
    · push_neg at hx
      have hTu_nonneg : 0 ≤ truncFun m (u x) := truncFun_nonneg hm (hu_nonneg x)
      have hTu_le : truncFun m (u x) ≤ C / R := by
        calc truncFun m (u x) ≤ u x := truncFun_le_self hm (hu_nonneg x)
          _ = |u x| := (abs_of_nonneg (hu_nonneg x)).symm
          _ ≤ C / (1 + ‖x‖) := (hu_decay x).1
          _ ≤ C / R := div_le_div_of_nonneg_left hC_nonneg hR_pos (by linarith)
      have hdu_le : ‖fderiv ℝ u x‖ ≤ C / R ^ 2 := by
        calc ‖fderiv ℝ u x‖ ≤ C / (1 + ‖x‖) ^ 2 := (hu_decay x).2
          _ ≤ C / R ^ 2 := div_le_div_of_nonneg_left hC_nonneg (pow_pos hR_pos 2)
              (pow_le_pow_left₀ hR_pos.le (by linarith) 2)
      have h1 : |truncFun m (u x)| * ‖fderiv ℝ χ_R x‖ * ‖fderiv ℝ u x‖ ≤
          (C / R) * (C_χ / R) * (C / R ^ 2) := by
        rw [abs_of_nonneg hTu_nonneg]
        have h12 : truncFun m (u x) * ‖fderiv ℝ χ_R x‖ ≤ (C / R) * (C_χ / R) :=
          mul_le_mul hTu_le (hχR_fderiv_bound x) (norm_nonneg _) (by positivity)
        exact mul_le_mul h12 hdu_le (norm_nonneg _) (by positivity)
      have h2 : (truncFun m (u x)) ^ 2 * ‖fderiv ℝ χ_R x‖ ^ 2 ≤
          (C / R) ^ 2 * (C_χ / R) ^ 2 := by
        exact mul_le_mul (pow_le_pow_left₀ hTu_nonneg hTu_le 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hχR_fderiv_bound x) 2) (sq_nonneg _) (by positivity)
      have hsum : (C / R) * (C_χ / R) * (C / R ^ 2) + (C / R) ^ 2 * (C_χ / R) ^ 2 =
          (C ^ 2 * C_χ + C ^ 2 * C_χ ^ 2) / R ^ 4 := by
        field_simp [hR_pos.ne'] <;> ring
      dsimp only [E]
      linarith
  have hE_int_le : ∫ x, E x ≤ 8 * V₁ * (C ^ 2 * C_χ + C ^ 2 * C_χ ^ 2) / R := by
    let K_err : ℝ := (C ^ 2 * C_χ + C ^ 2 * C_χ ^ 2) / R ^ 4
    calc ∫ x, E x
        = ∫ x in Metric.closedBall (0 : E3) (2 * R), E x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hE_zero_far).symm
      _ ≤ ∫ x in Metric.closedBall (0 : E3) (2 * R), K_err := by
          apply setIntegral_mono_on hE_int.integrableOn
            (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E3) (2 * R)))
            Metric.isClosed_closedBall.measurableSet
          intro x _
          exact hE_bound x
      _ = (volume (Metric.closedBall (0 : E3) (2 * R))).toReal * K_err := by
          simp [setIntegral_const, Measure.real]
      _ = (2 * R) ^ 3 * V₁ * K_err := by
          rw [volume_closedBall_scale (by positivity)]
      _ = 8 * V₁ * (C ^ 2 * C_χ + C ^ 2 * C_χ ^ 2) / R := by
          dsimp only [K_err]
          field_simp [hR_pos.ne'] <;> ring
  have hρ_int : Integrable ρ := hρ_test.1.continuous.integrable_of_hasCompactSupport hρ_test.2
  have hρψ_int : Integrable (fun x : E3 => ρ x * ψ x) :=
    (hρ_test.1.continuous.mul hψ_smooth.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
  have hρψ_le : ∫ x, ρ x * ψ x ≤ 2 * m := by
    calc ∫ x, ρ x * ψ x
        ≤ ∫ x, (2 * m) * ρ x := by
          apply integral_mono hρψ_int (hρ_int.const_mul (2 * m))
          intro x
          have hψ_le : ψ x ≤ 2 * m := by
            calc χ_R x * truncFun m (u x)
                ≤ 1 * (2 * m) := mul_le_mul bχ.le_one (truncFun_le_two_mul hm (u x))
                  (truncFun_nonneg hm (hu_nonneg x)) zero_le_one
              _ = 2 * m := one_mul _
          nlinarith [hρ_nonneg x]
      _ = 2 * m * ∫ x, ρ x := integral_const_mul _ _
      _ = 2 * m := by rw [hρ_int1, mul_one]
  have hψ_energy : ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ≤ 16 * Real.pi * m + A_err / R := by
    have hweak : ∫ x, fderiv ℝ ψ x (gradient u x) = 4 * Real.pi * ∫ x, ρ x * ψ x :=
      hu_weak ψ hψ_test
    calc ∫ x, ‖fderiv ℝ ψ x‖ ^ 2
        ≤ ∫ x, (2 * fderiv ℝ ψ x (gradient u x) + 2 * E x) :=
          integral_mono hf₁_int ((hf₂_int.const_mul 2).add (hE_int.const_mul 2)) hpt
      _ = 2 * (∫ x, fderiv ℝ ψ x (gradient u x)) + 2 * (∫ x, E x) := by
          rw [integral_add (hf₂_int.const_mul 2) (hE_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 2 * (4 * Real.pi * ∫ x, ρ x * ψ x) + 2 * (∫ x, E x) := by
          rw [hweak]
      _ ≤ 2 * (4 * Real.pi * (2 * m)) + 2 * (8 * V₁ * (C ^ 2 * C_χ + C ^ 2 * C_χ ^ 2) / R) := by
          have h1 : 2 * (4 * Real.pi * ∫ x, ρ x * ψ x) ≤ 2 * (4 * Real.pi * (2 * m)) := by
            have h8pi : 0 ≤ 8 * Real.pi := by positivity
            linarith [mul_le_mul_of_nonneg_left hρψ_le h8pi]
          linarith
      _ = 16 * Real.pi * m + A_err / R := by
          dsimp only [A_err]
          ring
  let φ : E3 → ℝ := fun x => m⁻¹ * ψ x
  refine ⟨φ, ⟨contDiff_const.mul hψ_smooth, hψ_supp.mul_left⟩, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (inv_nonneg.mpr hm.le)
      (mul_nonneg bχ.nonneg (truncFun_nonneg hm (hu_nonneg x)))
  · intro x hx hu_ge
    have hχ1 : χ_R x = 1 := hχR_one x (hx.trans hR₀_le)
    have hTge : m ≤ truncFun m (u x) := truncFun_ge_of_two_mul_le hm hu_ge
    calc (1 : ℝ) = m⁻¹ * (1 * m) := by field_simp [hm.ne'] <;> ring
      _ ≤ m⁻¹ * (χ_R x * truncFun m (u x)) := by
          rw [hχ1]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hm).le
  · have hφ_fderiv : ∀ x : E3, ‖fderiv ℝ φ x‖ ^ 2 = m⁻¹ ^ 2 * ‖fderiv ℝ ψ x‖ ^ 2 := by
      intro x
      have h1 : HasFDerivAt φ (m⁻¹ • fderiv ℝ ψ x) x :=
        ((hψ_smooth.differentiable (by simp) x).hasFDerivAt).const_mul m⁻¹
      rw [h1.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm), mul_pow]
    calc ∫ x, ‖fderiv ℝ φ x‖ ^ 2
        = ∫ x, m⁻¹ ^ 2 * ‖fderiv ℝ ψ x‖ ^ 2 := by simp_rw [hφ_fderiv]
      _ = m⁻¹ ^ 2 * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := integral_const_mul _ _
      _ ≤ m⁻¹ ^ 2 * (16 * Real.pi * m + A_err / R) :=
          mul_le_mul_of_nonneg_left hψ_energy (by positivity)
      _ = 16 * Real.pi / m + A_err / (m ^ 2 * R) := by
          field_simp [hm.ne', hR_pos.ne'] <;> ring
      _ ≤ 16 * Real.pi / m + δ := by linarith

/-- For a curve of finite length there are test functions `φ ≥ 0`, at least 1 near the curve, with `∫ |∇φ|²` as small as we like. -/
theorem curve_energy_small {γ : ℝ → E3} (hγ : ∃ K : ℝ≥0, LipschitzWith K γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : E3 → ℝ) (r : ℝ), 0 < r ∧ IsTest φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ Metric.cthickening r (γ '' Icc 0 1), 1 ≤ φ x) ∧
      ∫ x, ‖fderiv ℝ φ x‖ ^ 2 ≤ ε := by
  obtain ⟨K, hK⟩ := hγ
  let L : ℝ := max (K : ℝ) 1
  have hL_ge : 1 ≤ L := le_max_right _ _
  have hL_pos : 0 < L := by linarith
  have hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t| := by
    intro s t
    have h1 : dist (γ s) (γ t) ≤ (K : ℝ) * dist s t := hK.dist_le_mul s t
    rw [dist_eq_norm, Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  let m : ℝ := max (32 * Real.pi / ε) 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm_energy : 16 * Real.pi / m ≤ ε / 2 := by
    have h1 : 32 * Real.pi / ε ≤ m := le_max_left _ _
    have h2 : 32 * Real.pi ≤ m * ε := (div_le_iff₀ hε).mp h1
    rw [div_le_iff₀ hm_pos]
    linarith
  let k0 : ℕ := Nat.ceil (32 * L * m)
  let M : ℕ := 2 ^ k0
  have hM_ge1 : 1 ≤ M := Nat.one_le_pow k0 2 (by norm_num)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hharm : 4 * L * m ≤ ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 4) := by
    have hk : 32 * L * m ≤ (k0 : ℝ) := Nat.le_ceil _
    have h1 := harmonic_lower k0
    dsimp only [M]
    linarith
  let r : ℝ := L / (2 * (M : ℝ))
  have hr_pos : 0 < r := by positivity
  obtain ⟨η, hη_test, hη_nonneg, hη_int1, hη_zero⟩ := exists_smooth_bump hr_pos
  have hη_int : Integrable η := hη_test.1.continuous.integrable_of_hasCompactSupport hη_test.2
  let pt : ℕ → E3 := fun i => γ ((i : ℝ) / (2 * (M : ℝ)))
  let ρ : E3 → ℝ := fun x =>
    ((2 * (M : ℝ) + 1))⁻¹ * ∑ i ∈ Finset.range (2 * M + 1), η (x - pt i)
  have hρ_smooth : ContDiff ℝ ∞ ρ := by
    apply contDiff_const.mul
    exact ContDiff.sum fun i _ => hη_test.1.comp (contDiff_id.sub contDiff_const)
  have hρ_supp : HasCompactSupport ρ := by
    let B : ℝ := r + ∑ i ∈ Finset.range (2 * M + 1), ‖pt i‖
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) B)
    intro x hx
    by_contra hnot
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    apply hx
    have hsum0 : ∑ i ∈ Finset.range (2 * M + 1), η (x - pt i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply hη_zero
      have hpti : ‖pt i‖ ≤ ∑ j ∈ Finset.range (2 * M + 1), ‖pt j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (pt j)) hi
      have htri : ‖x‖ - ‖pt i‖ ≤ ‖x - pt i‖ := by
        have := norm_sub_norm_le x (pt i)
        linarith
      dsimp only [B] at hnot
      linarith
    simp [ρ, hsum0]
  have hρ_test : IsTest ρ := ⟨hρ_smooth, hρ_supp⟩
  have hρ_nonneg : ∀ x : E3, 0 ≤ ρ x := fun x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hη_nonneg _)
  have hρ_int1 : ∫ x, ρ x = 1 := by
    have hterm_int : ∀ i ∈ Finset.range (2 * M + 1), Integrable fun x : E3 => η (x - pt i) :=
      fun i _ => hη_int.comp_sub_right (pt i)
    calc ∫ x, ρ x
        = ((2 * (M : ℝ) + 1))⁻¹ * ∫ x, ∑ i ∈ Finset.range (2 * M + 1), η (x - pt i) :=
          integral_const_mul _ _
      _ = ((2 * (M : ℝ) + 1))⁻¹ * ∑ i ∈ Finset.range (2 * M + 1), ∫ x, η (x - pt i) := by
          rw [integral_finset_sum _ hterm_int]
      _ = ((2 * (M : ℝ) + 1))⁻¹ * ∑ _i ∈ Finset.range (2 * M + 1), (1 : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_sub_right_eq_self, hη_int1]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast
          exact inv_mul_cancel₀ (by positivity)
  have hpot_lower : ∀ x ∈ Metric.cthickening r (γ '' Icc 0 1), 2 * m ≤ newtonPot ρ x := by
    intro x hx
    obtain ⟨s₀, hs₀, hdist⟩ := exists_near_of_mem_cthickening hr_pos hx
    have hs₀0 : 0 ≤ s₀ := hs₀.1
    have hs₀1 : s₀ ≤ 1 := hs₀.2
    have hterm_div_int : ∀ i ∈ Finset.range (2 * M + 1),
        Integrable fun y : E3 => η (y - pt i) / ‖x - y‖ := by
      intro i _
      have hcont : Continuous fun y : E3 => η (y - pt i) :=
        hη_test.1.continuous.comp (continuous_id.sub continuous_const)
      have hsupp : HasCompactSupport fun y : E3 => η (y - pt i) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (pt i) r) fun y hy => by
          by_contra hnot
          simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
          exact hy (hη_zero (y - pt i) hnot.le)
      exact integrable_div_norm hcont hsupp x
    have hpot_eq : newtonPot ρ x =
        ((2 * (M : ℝ) + 1))⁻¹ *
          ∑ i ∈ Finset.range (2 * M + 1), ∫ y, η (y - pt i) / ‖x - y‖ := by
      unfold newtonPot
      have h1 : (fun y : E3 => ρ y / ‖x - y‖) =
          fun y => ((2 * (M : ℝ) + 1))⁻¹ * ∑ i ∈ Finset.range (2 * M + 1), η (y - pt i) / ‖x - y‖ := by
        ext y
        simp only [ρ, mul_div_assoc, Finset.sum_div]
      rw [h1, integral_const_mul, integral_finset_sum _ hterm_div_int]
    let g : ℕ → ℝ := fun i => (3 * r + L * |s₀ - (i : ℝ) / (2 * (M : ℝ))|)⁻¹
    have hterm_ge : ∀ i ∈ Finset.range (2 * M + 1),
        g i ≤ ∫ y, η (y - pt i) / ‖x - y‖ := by
      intro i hi
      let D : ℝ := 3 * r + L * |s₀ - (i : ℝ) / (2 * (M : ℝ))|
      have hD_pos : 0 < D := by positivity
      have h1 : g i = ∫ y, D⁻¹ * η (y - pt i) := by
        rw [integral_const_mul, integral_sub_right_eq_self, hη_int1, mul_one]
      rw [h1]
      apply integral_mono_ae ((hη_int.comp_sub_right (pt i)).const_mul D⁻¹) (hterm_div_int i hi)
      have hae : ∀ᵐ y : E3, y ≠ x := by
        rw [ae_iff]
        simp
      filter_upwards [hae] with y hy
      by_cases hyr : r ≤ ‖y - pt i‖
      · rw [hη_zero _ hyr, mul_zero, zero_div]
      · push_neg at hyr
        have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hy.symm
        have hxy_le : ‖x - y‖ ≤ D := by
          have hdecomp : x - y = (x - γ s₀) + (γ s₀ - pt i) + (pt i - y) := by abel
          have h1 : ‖(x - γ s₀) + (γ s₀ - pt i) + (pt i - y)‖ ≤
              ‖(x - γ s₀) + (γ s₀ - pt i)‖ + ‖pt i - y‖ := norm_add_le _ _
          have h2 : ‖(x - γ s₀) + (γ s₀ - pt i)‖ ≤ ‖x - γ s₀‖ + ‖γ s₀ - pt i‖ :=
            norm_add_le _ _
          have h3 : ‖x - y‖ = ‖(x - γ s₀) + (γ s₀ - pt i) + (pt i - y)‖ :=
            congrArg norm hdecomp
          have h4 : ‖pt i - y‖ = ‖y - pt i‖ := norm_sub_rev (pt i) y
          have hlip : ‖γ s₀ - pt i‖ ≤ L * |s₀ - (i : ℝ) / (2 * (M : ℝ))| :=
            hγ_lip s₀ ((i : ℝ) / (2 * (M : ℝ)))
          dsimp only [D]
          linarith
        have hinv : D⁻¹ ≤ ‖x - y‖⁻¹ := inv_anti₀ hxy_pos hxy_le
        calc D⁻¹ * η (y - pt i)
            ≤ ‖x - y‖⁻¹ * η (y - pt i) := mul_le_mul_of_nonneg_right hinv (hη_nonneg _)
          _ = η (y - pt i) / ‖x - y‖ := by rw [div_eq_inv_mul]
    have hsum_ge : ∑ j ∈ Finset.range M, (2 * (M : ℝ)) / (L * ((j : ℝ) + 4)) ≤
        ∑ i ∈ Finset.range (2 * M + 1), g i := by
      let a : ℕ := Nat.floor (s₀ * (2 * (M : ℝ)))
      have ha_le : (a : ℝ) ≤ s₀ * (2 * (M : ℝ)) := Nat.floor_le (by positivity)
      have ha_lt : s₀ * (2 * (M : ℝ)) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
      have ha_ub : a ≤ 2 * M := by
        have h1 : (a : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
          push_cast
          nlinarith
        exact_mod_cast h1
      have hg_nonneg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; positivity
      have hg_of_close : ∀ (i j : ℕ), |s₀ * (2 * (M : ℝ)) - (i : ℝ)| ≤ (j : ℝ) + 1 →
          (2 * (M : ℝ)) / (L * ((j : ℝ) + 4)) ≤ g i := by
        intro i j hclose
        have hdiff : |s₀ - (i : ℝ) / (2 * (M : ℝ))| ≤ ((j : ℝ) + 1) / (2 * (M : ℝ)) := by
          have heq : s₀ - (i : ℝ) / (2 * (M : ℝ)) =
              (s₀ * (2 * (M : ℝ)) - (i : ℝ)) / (2 * (M : ℝ)) := by
            field_simp [hM_pos.ne'] <;> ring
          rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
          exact div_le_div_of_nonneg_right hclose (by positivity)
        have hdenom : 3 * r + L * |s₀ - (i : ℝ) / (2 * (M : ℝ))| ≤
            L * ((j : ℝ) + 4) / (2 * (M : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hdiff hL_pos.le
          have halg : 3 * r + L * (((j : ℝ) + 1) / (2 * (M : ℝ))) =
              L * ((j : ℝ) + 4) / (2 * (M : ℝ)) := by
            dsimp only [r]
            ring
          linarith
        calc (2 * (M : ℝ)) / (L * ((j : ℝ) + 4))
            = (L * ((j : ℝ) + 4) / (2 * (M : ℝ)))⁻¹ := by rw [inv_div]
          _ ≤ (3 * r + L * |s₀ - (i : ℝ) / (2 * (M : ℝ))|)⁻¹ :=
              inv_anti₀ (by positivity) hdenom
      by_cases hhalf : s₀ ≤ 1 / 2
      · have ha_le_M : a ≤ M := by
          have h1 : (a : ℝ) ≤ (M : ℝ) := by nlinarith
          exact_mod_cast h1
        have hsub : (Finset.range M).image (fun j => a + j) ⊆ Finset.range (2 * M + 1) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨j, hj, rfl⟩ := hi
          rw [Finset.mem_range] at hj ⊢
          omega
        calc ∑ j ∈ Finset.range M, (2 * (M : ℝ)) / (L * ((j : ℝ) + 4))
            ≤ ∑ j ∈ Finset.range M, g (a + j) := by
              apply Finset.sum_le_sum
              intro j _
              apply hg_of_close
              rw [Nat.cast_add, abs_le]
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              constructor <;> linarith
          _ = ∑ i ∈ (Finset.range M).image (fun j => a + j), g i := by
              rw [Finset.sum_image]
              intro j₁ _ j₂ _ h
              dsimp only at h
              omega
          _ ≤ ∑ i ∈ Finset.range (2 * M + 1), g i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hg_nonneg i
      · push_neg at hhalf
        have hM_le_a : M ≤ a := Nat.le_floor (by nlinarith)
        have hsub : (Finset.range M).image (fun j => a - j) ⊆ Finset.range (2 * M + 1) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨j, hj, rfl⟩ := hi
          rw [Finset.mem_range] at hj ⊢
          omega
        calc ∑ j ∈ Finset.range M, (2 * (M : ℝ)) / (L * ((j : ℝ) + 4))
            ≤ ∑ j ∈ Finset.range M, g (a - j) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_range] at hj
              apply hg_of_close
              rw [Nat.cast_sub (by omega), abs_le]
              have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
              constructor <;> linarith
          _ = ∑ i ∈ (Finset.range M).image (fun j => a - j), g i := by
              rw [Finset.sum_image]
              intro j₁ hj₁ j₂ hj₂ h
              simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
              dsimp only at h
              omega
          _ ≤ ∑ i ∈ Finset.range (2 * M + 1), g i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hg_nonneg i
    have hratio : (1 : ℝ) / 2 ≤ (2 * (M : ℝ)) / (2 * (M : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      linarith
    have hsum_factor : ∑ j ∈ Finset.range M, (2 * (M : ℝ)) / (L * ((j : ℝ) + 4)) =
        (2 * (M : ℝ) / L) * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 4) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [hL_pos.ne', (by positivity : (0 : ℝ) < (j : ℝ) + 4).ne'] <;> ring
    have hS_nonneg : 0 ≤ ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 4) :=
      Finset.sum_nonneg fun j _ => by positivity
    calc 2 * m
        = (1 / (2 * L)) * (4 * L * m) := by field_simp [hL_pos.ne'] <;> ring
      _ ≤ (1 / (2 * L)) * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 4) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = ((1 / 2) / L) * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 4) := by
          field_simp [hL_pos.ne'] <;> ring
      _ ≤ (((2 * (M : ℝ)) / (2 * (M : ℝ) + 1)) / L) *
            ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 4) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hratio hL_pos.le) hS_nonneg
      _ = ((2 * (M : ℝ) + 1))⁻¹ *
            ((2 * (M : ℝ) / L) * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 4)) := by
          field_simp [hL_pos.ne', (by positivity : (0 : ℝ) < 2 * (M : ℝ) + 1).ne'] <;> ring
      _ = ((2 * (M : ℝ) + 1))⁻¹ *
            ∑ j ∈ Finset.range M, (2 * (M : ℝ)) / (L * ((j : ℝ) + 4)) := by
          rw [← hsum_factor]
      _ ≤ ((2 * (M : ℝ) + 1))⁻¹ * ∑ i ∈ Finset.range (2 * M + 1), g i :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      _ ≤ ((2 * (M : ℝ) + 1))⁻¹ *
            ∑ i ∈ Finset.range (2 * M + 1), ∫ y, η (y - pt i) / ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_ge) (by positivity)
      _ = newtonPot ρ x := hpot_eq.symm
  let R₀ : ℝ := 2 * r + L + ‖γ 0‖ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨φ, hφ_test, hφ_nonneg, hφ_ge1, hφ_energy⟩ :=
    energy_bound_of_density hρ_test hρ_nonneg hρ_int1 hm_pos hR₀_pos (half_pos hε)
  refine ⟨φ, r, hr_pos, hφ_test, hφ_nonneg, ?_, by linarith⟩
  intro x hx
  obtain ⟨s₀, hs₀, hdist⟩ := exists_near_of_mem_cthickening hr_pos hx
  have hx_norm : ‖x‖ ≤ R₀ := by
    have hdecomp : x = (x - γ s₀) + (γ s₀ - γ 0) + γ 0 := by abel
    have hlip0 : ‖γ s₀ - γ 0‖ ≤ L := by
      have h1 := hγ_lip s₀ 0
      rw [sub_zero, abs_of_nonneg hs₀.1] at h1
      nlinarith [hs₀.2]
    have h1 : ‖(x - γ s₀) + (γ s₀ - γ 0) + γ 0‖ ≤
        ‖(x - γ s₀) + (γ s₀ - γ 0)‖ + ‖γ 0‖ := norm_add_le _ _
    have h2 : ‖(x - γ s₀) + (γ s₀ - γ 0)‖ ≤ ‖x - γ s₀‖ + ‖γ s₀ - γ 0‖ :=
      norm_add_le _ _
    have h3 : ‖x‖ = ‖(x - γ s₀) + (γ s₀ - γ 0) + γ 0‖ := congrArg norm hdecomp
    dsimp only [R₀]
    linarith
  exact hφ_ge1 x hx_norm (hpot_lower x hx)

end MagneticThreshold

end
