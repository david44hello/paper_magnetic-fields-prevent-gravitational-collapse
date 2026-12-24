/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The gravitational field of an integrable density -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

local notation "𝕎" => Measure.prod (volume : Measure E3) (volume : Measure E3)
local notation:max "𝔹(" R ")" => Metric.ball (0 : E3) R
local notation "𝕊(" x "," y "," e ")" => √(‖x - y‖ ^ 2 + e ^ 2)
local notation "𝔽(" φ "," x "," y ")" => fderiv ℝ φ x (x - y) / ‖x - y‖ ^ 3
local notation "𝕂(" a "," x "," y ")" => (a / ‖x - y‖ ^ 3) • (x - y)
local notation "𝕁(" φ "," v "," x "," y ")" => fderiv ℝ φ x v / ‖x - y‖
local notation "ℍ(" φ "," v "," x "," y ")" => φ x * ⟪x - y, v⟫ / ‖x - y‖ ^ 3
local notation "𝕖(" n ")" => 1 / ((n : ℝ) + 1)

variable {φ ρ : E3 → ℝ} {p : ℕ} {a b t s C R e : ℝ}

section general
variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]

private lemma ic [NormedSpace ℝ F] {f g : α → F} (h : ∀ x, f x = g x) :
    ∫ x, f x ∂μ = ∫ x, g x ∂μ := integral_congr_ae (ae_of_all _ h)

private lemma bd {f : α → F} {g : α → ℝ} (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖ ≤ g x) : Integrable f μ := hg.mono' hf (ae_of_all _ h)

private lemma of_supp {f : α → ℝ} {A : Set α} (h : IntegrableOn f A μ)
    (hs : ∀ x, x ∉ A → f x = 0) : Integrable f μ :=
  (integrableOn_iff_integrable_of_support_subset fun x hx =>
    by_contra fun h' => Function.mem_support.1 hx (hs x h')).1 h
end general

private lemma dim3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin

private lemma dim2 : Module.finrank ℝ E3 - 1 = 2 := by have h := dim3; omega

private lemma nontriv : Nontrivial E3 :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by have h := dim3; omega)

private lemma inv_cube (ht : t ≠ 0) : (t⁻¹) ^ 2 * t ^ 3 = t := by
  have h : t ^ 3 = t ^ 2 * t := by ring
  rw [h, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 ht), one_mul]

private lemma cube_bound (ht : 0 ≤ t) (h : |a| ≤ C * t) : |a / t ^ 3| ≤ C * (t⁻¹) ^ 2 := by
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0]; simp
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm h0)
    rwa [abs_div, abs_of_pos (pow_pos hp 3), div_le_iff₀ (pow_pos hp 3), mul_assoc, inv_cube h0]

private lemma norm_kernel (a : ℝ) (z : E3) : ‖(a / ‖z‖ ^ 3) • z‖ = |a| * (‖z‖⁻¹) ^ 2 := by
  have h3 : (0 : ℝ) ≤ ‖z‖ ^ 3 := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg h3]
  rcases eq_or_ne ‖z‖ 0 with h0 | h0
  · rw [h0]; simp
  · rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 h0), mul_assoc, inv_cube h0]

private lemma sqrt_alg (a s : ℝ) : -(2 * a / (2 * s)) / s ^ 2 = -(a / s ^ 3) := by
  have h3 : s * s ^ 2 = s ^ 3 := by ring
  rw [mul_div_mul_left a s two_ne_zero, neg_div, div_div, h3]

private lemma le_reg (ht : 0 ≤ t) (e : ℝ) : t ≤ √(t ^ 2 + e ^ 2) :=
  calc t = √(t ^ 2) := (Real.sqrt_sq ht).symm
    _ ≤ √(t ^ 2 + e ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg e])

private lemma dom1 (ht : 0 < t) (h : t ≤ s) : ‖s⁻¹ * b‖ ≤ |b / t| := by
  have e1 : ‖s⁻¹ * b‖ = |b| * s⁻¹ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (ht.trans_le h)), mul_comm]
  rw [e1, abs_div, abs_of_pos ht, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ ht h) (abs_nonneg _)

private lemma dom2 (ht : 0 < t) (h : t ≤ s) : ‖a / s ^ 3 * b‖ ≤ |b * a / t ^ 3| := by
  have e1 : ‖a / s ^ 3 * b‖ = |b| * |a| / s ^ 3 := by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos (ht.trans_le h) 3)]
    ring
  rw [e1, abs_div, abs_mul, abs_of_pos (pow_pos ht 3)]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_pos ht 3)
    (pow_le_pow_left₀ ht.le h 3)

private lemma lim0 (ht : 0 < t) :
    Tendsto (fun n : ℕ => √(t ^ 2 + (𝕖(n)) ^ 2)) atTop (𝓝 t) := by
  have h := (Real.continuous_sqrt.tendsto _).comp
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_add (t ^ 2))
  have h3 : √(t ^ 2 + 0 ^ 2) = t := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ht.le]
  rw [h3] at h
  exact h

private lemma lim1 (ht : 0 < t) (b : ℝ) :
    Tendsto (fun n : ℕ => (√(t ^ 2 + (𝕖(n)) ^ 2))⁻¹ * b) atTop (𝓝 (b / t)) := by
  have h := ((lim0 ht).inv₀ ht.ne').mul_const b
  rw [← div_eq_inv_mul] at h
  exact h

private lemma lim2 (ht : 0 < t) (a b : ℝ) :
    Tendsto (fun n : ℕ => a / √(t ^ 2 + (𝕖(n)) ^ 2) ^ 3 * b) atTop (𝓝 (b * a / t ^ 3)) := by
  have h0 : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
  have h := (h0.div ((lim0 ht).pow 3) (pow_ne_zero 3 ht.ne')).mul_const b
  have e : a / t ^ 3 * b = b * a / t ^ 3 := by ring
  rw [e] at h
  exact h

private lemma ker_ball (hp : p ≤ 2) : IntegrableOn (fun x : E3 => (‖x‖⁻¹) ^ p) 𝔹(1) := by
  haveI := nontriv
  refine (integrableOn_fun_norm_addHaar (volume : Measure E3) (f := fun r : ℝ => (r⁻¹) ^ p)
    (r := 1)).2 ?_
  have h0 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hm : Measurable fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • (y⁻¹) ^ p := by fun_prop
  refine Integrable.mono' (h0.mono_set Ioo_subset_Icc_self) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr0 : 0 < r := hr.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
  have h2 : r ^ (Module.finrank ℝ E3 - 1) • (r⁻¹) ^ p = r ^ k := by
    rw [dim2, smul_eq_mul, hk, pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ hr0.ne',
      one_pow, one_mul]
  show ‖r ^ (Module.finrank ℝ E3 - 1) • (r⁻¹) ^ p‖ ≤ (1 : ℝ)
  rw [h2, Real.norm_of_nonneg (pow_nonneg hr0.le k)]
  exact pow_le_one₀ hr0.le hr.2.le

private lemma ker_near (hp : p ≤ 2) :
    ∃ k : E3 → ℝ, Integrable k ∧ ∀ x, (‖x‖⁻¹) ^ p ≤ k x + 1 := by
  refine ⟨(𝔹(1)).indicator fun x => (‖x‖⁻¹) ^ p,
    (integrable_indicator_iff measurableSet_ball).2 (ker_ball hp), fun x => ?_⟩
  by_cases hx : x ∈ 𝔹(1)
  · rw [Set.indicator_of_mem hx]
    linarith
  · rw [Set.indicator_of_notMem hx, zero_add]
    exact pow_le_one₀ (inv_nonneg.2 (norm_nonneg x))
      (inv_le_one_of_one_le₀ (not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)))

private lemma ker_single (hp : p ≤ 2) (y : E3) (R : ℝ) :
    IntegrableOn (fun x : E3 => (‖x - y‖⁻¹) ^ p) 𝔹(R) := by
  obtain ⟨k, hk, hkb⟩ := ker_near hp
  have h1 : IntegrableOn (fun x : E3 => k (x - y)) 𝔹(R) := (hk.comp_sub_right y).integrableOn
  have h2 : IntegrableOn (fun _ : E3 => (1 : ℝ)) (Metric.closedBall (0 : E3) R) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E3) R)
  have hm : Measurable fun x : E3 => (‖x - y‖⁻¹) ^ p := by fun_prop
  refine bd (Integrable.add h1 (h2.mono_set Metric.ball_subset_closedBall))
    hm.aestronglyMeasurable fun x => ?_
  rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 (norm_nonneg (x - y))) p)]
  exact hkb (x - y)

private lemma ker_prod (hρ : Integrable ρ) (hp : p ≤ 2) (R : ℝ) :
    IntegrableOn (fun q : E3 × E3 => |ρ q.2| * (‖q.1 - q.2‖⁻¹) ^ p) (𝔹(R) ×ˢ univ) 𝕎 := by
  obtain ⟨k, hk, hkb⟩ := ker_near hp
  have h1 : Integrable (fun q : E3 × E3 => |ρ q.2| * k (q.1 - q.2)) 𝕎 := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      Integrable.convolution_integrand (μ := (volume : Measure E3)) (ν := (volume : Measure E3))
        (ContinuousLinearMap.mul ℝ ℝ) hρ.abs hk
  have h2 : IntegrableOn (fun q : E3 × E3 => |ρ q.2|) (𝔹(R) ×ˢ univ) 𝕎 := by
    haveI : IsFiniteMeasure ((volume : Measure E3).restrict 𝔹(R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h := hρ.abs.comp_snd ((volume : Measure E3).restrict 𝔹(R))
    unfold IntegrableOn
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact h
  have m1 : AEStronglyMeasurable (fun q : E3 × E3 => |ρ q.2|) 𝕎 :=
    hρ.abs.aestronglyMeasurable.comp_snd
  have m2 : Measurable fun q : E3 × E3 => (‖q.1 - q.2‖⁻¹) ^ p := by fun_prop
  refine bd (Integrable.add h1.integrableOn h2) (m1.mul m2.aestronglyMeasurable).restrict
    fun q => ?_
  show ‖|ρ q.2| * (‖q.1 - q.2‖⁻¹) ^ p‖ ≤ |ρ q.2| * k (q.1 - q.2) + |ρ q.2|
  rw [Real.norm_of_nonneg
    (mul_nonneg (abs_nonneg (ρ q.2)) (pow_nonneg (inv_nonneg.2 (norm_nonneg (q.1 - q.2))) p))]
  refine (mul_le_mul_of_nonneg_left (hkb (q.1 - q.2)) (abs_nonneg _)).trans (le_of_eq ?_)
  ring

private lemma weighted {k : E3 → E3 → ℝ} (hm : Measurable fun q : E3 × E3 => k q.1 q.2)
    (hp : p ≤ 2) (hb : ∀ x y, |k x y| ≤ C * (‖x - y‖⁻¹) ^ p)
    (hs : ∀ x y, x ∉ 𝔹(R) → k x y = 0) (y : E3) : Integrable fun x => k x y := by
  have m : Measurable fun x => k x y := hm.comp (measurable_id.prodMk measurable_const)
  exact of_supp (A := 𝔹(R)) (bd (Integrable.const_mul (ker_single hp y R) C)
    m.aestronglyMeasurable fun x => hb x y) fun x hx => hs x y hx

private lemma weighted_prod (hρ : Integrable ρ) {k : E3 → E3 → ℝ}
    (hm : Measurable fun q : E3 × E3 => k q.1 q.2) (hp : p ≤ 2)
    (hb : ∀ x y, |k x y| ≤ C * (‖x - y‖⁻¹) ^ p) (hs : ∀ x y, x ∉ 𝔹(R) → k x y = 0) :
    Integrable (Function.uncurry fun x y : E3 => ρ y * k x y) 𝕎 := by
  have m1 : AEStronglyMeasurable (fun q : E3 × E3 => ρ q.2) 𝕎 :=
    hρ.aestronglyMeasurable.comp_snd
  have h1 : IntegrableOn (fun q : E3 × E3 => ρ q.2 * k q.1 q.2) (𝔹(R) ×ˢ univ) 𝕎 := by
    refine bd (Integrable.const_mul (ker_prod hρ hp R) C)
      (m1.mul hm.aestronglyMeasurable).restrict fun q => ?_
    show ‖ρ q.2 * k q.1 q.2‖ ≤ C * (|ρ q.2| * (‖q.1 - q.2‖⁻¹) ^ p)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb q.1 q.2) (abs_nonneg _)).trans (le_of_eq ?_)
    ring
  refine of_supp h1 fun q hq => ?_
  show ρ q.2 * k q.1 q.2 = 0
  rw [hs _ _ fun h => hq (Set.mem_prod.2 ⟨h, mem_univ _⟩), mul_zero]

private lemma from_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E3 × E3 → F}
    (h : ∀ R : ℝ, IntegrableOn H (𝔹(R) ×ˢ univ) 𝕎) :
    (∀ᵐ x : E3, Integrable fun y : E3 => H (x, y)) ∧
      LocallyIntegrable fun x : E3 => ∫ y : E3, H (x, y) := by
  have h' : ∀ R : ℝ, Integrable H (((volume : Measure E3).restrict 𝔹(R)).prod volume) := by
    intro R
    have h1 := h R
    unfold IntegrableOn at h1
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
  refine ⟨?_, fun x => ⟨𝔹(‖x‖ + 1), Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 (by linarith)), (h' (‖x‖ + 1)).integral_prod_left⟩⟩
  have h1 : ∀ n : ℕ, ∀ᵐ x : E3, x ∈ 𝔹((n : ℝ)) → Integrable fun y : E3 => H (x, y) :=
    fun n => (ae_restrict_iff' measurableSet_ball).1 (h' (n : ℝ)).prod_right_ae
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (mem_ball_zero_iff.2 hn)

private lemma c1 (hφ : IsTest φ) : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)

private lemma cD (hφ : IsTest φ) : Continuous (fderiv ℝ φ) :=
  (c1 hφ).continuous_fderiv one_ne_zero

private lemma bounds (hφ : IsTest φ) :
    ∃ C R : ℝ, 0 ≤ C ∧ (∀ x, |φ x| ≤ C) ∧ (∀ x v, |fderiv ℝ φ x v| ≤ C * ‖v‖) ∧
      (∀ x, x ∉ 𝔹(R) → φ x = 0) ∧ (∀ x, x ∉ 𝔹(R) → fderiv ℝ φ x = 0) := by
  have hs : HasCompactSupport φ := hφ.2
  obtain ⟨C₁, h₁⟩ := hs.exists_bound_of_continuous (c1 hφ).continuous
  obtain ⟨C₂, h₂⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (cD hφ)
  have hK : IsCompact (tsupport φ) := hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E3)
  refine ⟨max C₁ C₂, R, (norm_nonneg (φ 0)).trans ((h₁ 0).trans (le_max_left _ _)),
    fun x => (h₁ x).trans (le_max_left _ _), fun x v => ?_,
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hR h),
    fun x hx => by_contra fun h => hx (hR (support_fderiv_subset ℝ (Function.mem_support.2 h)))⟩
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ φ x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((h₂ x).trans (le_max_right _ _)) (norm_nonneg v))

private lemma cont_int {h : E3 → ℝ} (hc : Continuous h) (R : ℝ) (hs : ∀ x, x ∉ 𝔹(R) → h x = 0) :
    Integrable h :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E3) R)
    fun x hx => hs x fun h' => hx (Metric.ball_subset_closedBall h'))

private lemma polar {f : E3 → ℝ} (hf : Integrable f) :
    ∫ x, f x = ∫ w : Metric.sphere (0 : E3) 1,
      (∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • (w : E3))) ∂((volume : Measure E3).toSphere) := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  rw [dim2] at hmp
  have hemb := (homeomorphUnitSphereProd E3).measurableEmbedding
  let F : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ := fun q => f ((q.2 : ℝ) • (q.1 : E3))
  have hF : ∀ x : ({0}ᶜ : Set E3), f (x : E3) = F (homeomorphUnitSphereProd E3 x) := by
    intro x
    have h := congrArg Subtype.val ((homeomorphUnitSphereProd E3).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at h
    exact (congrArg f h).symm
  have h1 : ∫ x, f x =
      ∫ x : ({0}ᶜ : Set E3), f (x : E3) ∂(Measure.comap Subtype.val (volume : Measure E3)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
  have h3 : IntegrableOn f ({0}ᶜ : Set E3) := hf.integrableOn
  have hint : Integrable F ((volume : Measure E3).toSphere.prod (Measure.volumeIoiPow 2)) :=
    (hmp.integrable_comp_emb hemb).1
      (((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 h3).congr
        (ae_of_all _ hF))
  refine h1.trans (((ic hF).trans (hmp.integral_comp hemb F)).trans ?_)
  rw [integral_prod _ hint]
  refine ic fun w => ?_
  show ∫ r : Ioi (0 : ℝ), f ((r : ℝ) • (w : E3)) ∂(Measure.volumeIoiPow 2) =
    ∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • (w : E3))
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
    fun a : ℝ => Real.toNNReal (a ^ 2) • f (a • (w : E3))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    show Real.toNNReal (r ^ 2) • f (r • (w : E3)) = r ^ 2 * f (r • (w : E3))
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private lemma ray (hφ : IsTest φ) (y w : E3) (hw : ‖w‖ = 1) :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * 𝔽(φ, (r • w + y), y) = -φ y := by
  obtain ⟨C, R, -, -, -, h3, -⟩ := bounds hφ
  have hl : ContDiff ℝ 1 (fun r : ℝ => r • w + y) :=
    (contDiff_id.smul contDiff_const).add contDiff_const
  have hc : ContDiff ℝ 1 (fun r : ℝ => φ (r • w + y)) := (c1 hφ).comp hl
  have hs : HasCompactSupport (fun r : ℝ => φ (r • w + y)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(|R| + ‖y‖)) (b := |R| + ‖y‖))
      fun r hr => h3 _ fun hmem => hr ?_
    have h4 : ‖r • w + y‖ < R := mem_ball_zero_iff.1 hmem
    have h5 : |r| ≤ ‖r • w + y‖ + ‖y‖ := by
      calc |r| = ‖r • w + y - y‖ := by
            rw [add_sub_cancel_right, norm_smul, hw, mul_one, Real.norm_eq_abs]
        _ ≤ ‖r • w + y‖ + ‖y‖ := norm_sub_le _ _
    exact Set.mem_Icc.2 (abs_le.1 (by linarith [le_abs_self R]))
  have hder : ∀ r : ℝ, deriv (fun r : ℝ => φ (r • w + y)) r = fderiv ℝ φ (r • w + y) w := by
    intro r
    have ha := ((hasDerivAt_id' r).smul_const w).add_const y
    rw [one_smul] at ha
    have hb : HasDerivAt (fun r : ℝ => φ (r • w + y)) (fderiv ℝ φ (r • w + y) w) r :=
      HasFDerivAt.comp_hasDerivAt (x := r) (f := fun r : ℝ => r • w + y)
        ((c1 hφ).differentiable one_ne_zero (r • w + y)).hasFDerivAt ha
    exact hb.deriv
  have key : ∫ r in Ioi (0 : ℝ), deriv (fun r : ℝ => φ (r • w + y)) r =
      -φ ((0 : ℝ) • w + y) := hs.integral_Ioi_deriv_eq hc 0
  rw [zero_smul, zero_add] at key
  rw [← key]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  show r ^ 2 * 𝔽(φ, (r • w + y), y) = deriv (fun r : ℝ => φ (r • w + y)) r
  rw [hder, add_sub_cancel_right, map_smul, norm_smul, hw, mul_one, Real.norm_of_nonneg hr0.le,
    smul_eq_mul, mul_div_assoc', div_eq_iff (pow_ne_zero 3 hr0.ne')]
  ring

private lemma flux_meas (hφ : IsTest φ) : Measurable fun q : E3 × E3 => 𝔽(φ, q.1, q.2) := by
  have h2 : Continuous fun q : E3 × E3 => fderiv ℝ φ q.1 (q.1 - q.2) :=
    ((cD hφ).comp continuous_fst).clm_apply (continuous_fst.sub continuous_snd)
  exact h2.measurable.div (by fun_prop)

private lemma unit_ball : (volume : Measure E3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
  have h : (0 : ℝ) ≤ Real.pi * 4 / 3 := by positivity
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal h]

/-- The flux of the Newtonian kernel against a test function. -/
theorem kernel_test {ψ : E3 → ℝ} (hψ : IsTest ψ) (y : E3) :
    ∫ x, fderiv ℝ ψ x (x - y) / ‖x - y‖ ^ 3 = -(4 * Real.pi) * ψ y := by
  obtain ⟨C, R, -, -, h2, -, h4⟩ := bounds hψ
  have hint : Integrable fun x : E3 => 𝔽(ψ, x, y) :=
    weighted (k := fun x y : E3 => 𝔽(ψ, x, y)) (C := C) (R := R) (flux_meas hψ) le_rfl
      (fun x y => cube_bound (norm_nonneg _) (h2 x (x - y))) (fun x y hx => by simp [h4 x hx]) y
  have e1 : ∫ x : E3, 𝔽(ψ, (x + y), y) = ∫ x : E3, 𝔽(ψ, x, y) :=
    integral_add_right_eq_self (μ := (volume : Measure E3)) (fun x : E3 => 𝔽(ψ, x, y)) y
  have hi : Integrable fun x : E3 => 𝔽(ψ, (x + y), y) := hint.comp_add_right y
  have hw : ∀ w : Metric.sphere (0 : E3) 1,
      ∫ r in Ioi (0 : ℝ), r ^ 2 * 𝔽(ψ, (r • (w : E3) + y), y) = -ψ y :=
    fun w => ray hψ y (w : E3) (mem_sphere_zero_iff_norm.1 w.2)
  have e2 : ∫ x : E3, 𝔽(ψ, (x + y), y) =
      ∫ _ : Metric.sphere (0 : E3) 1, -ψ y ∂((volume : Measure E3).toSphere) :=
    (polar hi).trans (integral_congr_ae (ae_of_all _ hw))
  have hS := Measure.toSphere_real_apply_univ (volume : Measure E3)
  rw [dim3, unit_ball] at hS
  refine (e1.symm.trans e2).trans ?_
  rw [integral_const, hS, smul_eq_mul]
  push_cast
  ring

private lemma pot_int (hρ : Integrable ρ) (R : ℝ) :
    IntegrableOn (fun q : E3 × E3 => ρ q.2 / ‖q.1 - q.2‖) (𝔹(R) ×ˢ univ) 𝕎 := by
  have m1 : AEStronglyMeasurable (fun q : E3 × E3 => ρ q.2) 𝕎 :=
    hρ.aestronglyMeasurable.comp_snd
  have m2 : Measurable fun q : E3 × E3 => ‖q.1 - q.2‖⁻¹ := by fun_prop
  have m : AEStronglyMeasurable (fun q : E3 × E3 => ρ q.2 * ‖q.1 - q.2‖⁻¹) 𝕎 :=
    m1.mul m2.aestronglyMeasurable
  simp only [← div_eq_mul_inv] at m
  refine bd (ker_prod hρ (p := 1) (by norm_num) R) m.restrict fun q => ?_
  rw [Real.norm_eq_abs, abs_div, abs_norm, pow_one, div_eq_mul_inv]

private lemma field_int (hρ : Integrable ρ) (R : ℝ) :
    IntegrableOn (fun q : E3 × E3 => 𝕂(ρ q.2, q.1, q.2)) (𝔹(R) ×ˢ univ) 𝕎 := by
  have m1 : AEStronglyMeasurable (fun q : E3 × E3 => ρ q.2) 𝕎 :=
    hρ.aestronglyMeasurable.comp_snd
  have m2 : Measurable fun q : E3 × E3 => (‖q.1 - q.2‖ ^ 3)⁻¹ := by fun_prop
  have m3 : Measurable fun q : E3 × E3 => q.1 - q.2 := by fun_prop
  have m : AEStronglyMeasurable
      (fun q : E3 × E3 => (ρ q.2 * (‖q.1 - q.2‖ ^ 3)⁻¹) • (q.1 - q.2)) 𝕎 :=
    (m1.mul m2.aestronglyMeasurable).smul m3.aestronglyMeasurable
  simp only [← div_eq_mul_inv] at m
  exact bd (ker_prod hρ (p := 2) le_rfl R) m.restrict fun q => (norm_kernel _ _).le

/-- For almost every point the integrals that define the potential and the field converge absolutely, and both are locally integrable. -/
theorem grav_integrable (G : ℝ) {ρ : E3 → ℝ} (hρ : Integrable ρ) :
    (∀ᵐ x, Integrable fun y => ρ y / ‖x - y‖) ∧ (∀ᵐ x, Integrable fun y => (ρ y / ‖x - y‖ ^ 3) • (x - y)) ∧
      LocallyIntegrable (gravPotential G ρ) ∧ LocallyIntegrable (gravField G ρ) := by
  have hP := from_prod (pot_int hρ)
  have hV := from_prod (field_int hρ)
  refine ⟨hP.1, hV.1, fun x => ?_, fun x => ?_⟩
  · obtain ⟨A, hA, h⟩ := hP.2 x
    refine ⟨A, hA, ?_⟩
    show Integrable (fun x : E3 => -G * ∫ y, ρ y / ‖x - y‖) (volume.restrict A)
    exact Integrable.const_mul h (-G)
  · obtain ⟨A, hA, h⟩ := hV.2 x
    refine ⟨A, hA, ?_⟩
    show Integrable (fun x : E3 => -G • ∫ y, 𝕂(ρ y, x, y)) (volume.restrict A)
    exact Integrable.smul (-G) h

theorem gravField_weakDiv (G : ℝ) {ρ : E3 → ℝ} (hρ : Integrable ρ) :
    HasWeakDiv (gravField G ρ) fun x => -(4 * Real.pi * G) * ρ x := by
  refine ⟨(grav_integrable G hρ).2.2.2, (hρ.const_mul _).locallyIntegrable, fun φ hφ => ?_⟩
  obtain ⟨C, R, -, -, h2, -, h4⟩ := bounds hφ
  have hT := weighted_prod hρ (k := fun x y : E3 => 𝔽(φ, x, y)) (C := C) (R := R)
    (flux_meas hφ) le_rfl (fun x y => cube_bound (norm_nonneg _) (h2 x (x - y)))
    (fun x y hx => by simp [h4 x hx])
  have lhs : ∫ x, fderiv ℝ φ x (gravField G ρ x) = ∫ x, -G * ∫ y, ρ y * 𝔽(φ, x, y) := by
    refine integral_congr_ae ?_
    filter_upwards [(grav_integrable G hρ).2.1] with x hx
    have e1 : fderiv ℝ φ x (∫ y, 𝕂(ρ y, x, y)) = ∫ y, ρ y * 𝔽(φ, x, y) := by
      refine ((fderiv ℝ φ x).integral_comp_comm hx).symm.trans (ic fun y => ?_)
      rw [map_smul, smul_eq_mul]
      ring
    show fderiv ℝ φ x (-G • ∫ y, 𝕂(ρ y, x, y)) = _
    rw [map_smul, smul_eq_mul, e1]
  have swap : ∫ x, ∫ y, ρ y * 𝔽(φ, x, y) = ∫ y, -(4 * Real.pi) * (ρ y * φ y) := by
    refine (integral_integral_swap hT).trans (ic fun y => ?_)
    rw [integral_const_mul, kernel_test hφ y]
    ring
  rw [lhs, integral_const_mul, swap, ← integral_const_mul, ← integral_neg]
  refine ic fun x => ?_
  show -G * (-(4 * Real.pi) * (ρ x * φ x)) = -(-(4 * Real.pi * G) * ρ x * φ x)
  ring

private lemma reg_pos (x y : E3) (he : 0 < e) : 0 < ‖x - y‖ ^ 2 + e ^ 2 := by positivity

private lemma reg_ne (x y : E3) (he : 0 < e) : 𝕊(x, y, e) ≠ 0 :=
  (Real.sqrt_pos.2 (reg_pos x y he)).ne'

private lemma reg_deriv (v y x : E3) (he : 0 < e) :
    DifferentiableAt ℝ (fun z : E3 => (𝕊(z, y, e))⁻¹) x ∧
      fderiv ℝ (fun z : E3 => (𝕊(z, y, e))⁻¹) x v = -(⟪x - y, v⟫ / 𝕊(x, y, e) ^ 3) := by
  have hd : DifferentiableAt ℝ (fun z : E3 => (𝕊(z, y, e))⁻¹) x := by
    have h1 : DifferentiableAt ℝ (fun z : E3 => z - y) x := by fun_prop
    have h2 : DifferentiableAt ℝ (fun z : E3 => ‖z - y‖ ^ 2 + e ^ 2) x :=
      (h1.norm_sq ℝ).add_const _
    exact (h2.sqrt (reg_pos x y he).ne').inv (reg_ne x y he)
  refine ⟨hd, ?_⟩
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    rwa [one_smul] at h
  have h0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have hA : HasDerivAt (fun t : ℝ => (𝕊((x + t • v), y, e))⁻¹)
      (fderiv ℝ (fun z : E3 => (𝕊(z, y, e))⁻¹) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hd.hasFDerivAt hl h0.symm
  have h2 : HasDerivAt (fun t : ℝ => ‖x + t • v - y‖ ^ 2 + e ^ 2)
      (2 * ⟪x + (0 : ℝ) • v - y, v⟫) 0 := (hl.sub_const y).norm_sq.add_const (e ^ 2)
  have hB : HasDerivAt (fun t : ℝ => (𝕊((x + t • v), y, e))⁻¹)
      (-(2 * ⟪x + (0 : ℝ) • v - y, v⟫ / (2 * 𝕊((x + (0 : ℝ) • v), y, e))) /
        𝕊((x + (0 : ℝ) • v), y, e) ^ 2) 0 := (h2.sqrt (reg_pos _ y he).ne').inv (reg_ne _ y he)
  rw [hA.unique hB, h0, sqrt_alg]

private lemma reg_cont (y : E3) (e : ℝ) : Continuous fun x : E3 => 𝕊(x, y, e) := by
  have h : Continuous fun x : E3 => ‖x - y‖ ^ 2 + e ^ 2 := by fun_prop
  exact Real.continuous_sqrt.comp h

private lemma cont1 (hφ : IsTest φ) (v y : E3) (he : 0 < e) :
    Continuous fun x : E3 => (𝕊(x, y, e))⁻¹ * fderiv ℝ φ x v :=
  ((reg_cont y e).inv₀ fun x => reg_ne x y he).mul ((cD hφ).clm_apply continuous_const)

private lemma cont2 (hφ : IsTest φ) (v y : E3) (he : 0 < e) :
    Continuous fun x : E3 => ⟪x - y, v⟫ / 𝕊(x, y, e) ^ 3 * φ x := by
  have h1 : Continuous fun x : E3 => ⟪x - y, v⟫ := by fun_prop
  exact (h1.div ((reg_cont y e).pow 3) fun x => pow_ne_zero 3 (reg_ne x y he)).mul
    (c1 hφ).continuous

private lemma reg_ibp (hφ : IsTest φ) (v y : E3) (he : 0 < e) :
    ∫ x, (𝕊(x, y, e))⁻¹ * fderiv ℝ φ x v = ∫ x, ⟪x - y, v⟫ / 𝕊(x, y, e) ^ 3 * φ x := by
  obtain ⟨C, R, -, -, -, h3, h4⟩ := bounds hφ
  have hk : ∀ x : E3, -(⟪x - y, v⟫ / 𝕊(x, y, e) ^ 3 * φ x) =
      fderiv ℝ (fun z : E3 => (𝕊(z, y, e))⁻¹) x v * φ x := fun x => by
    rw [(reg_deriv v y x he).2, neg_mul]
  have i0 := cont_int (cont2 hφ v y he) R fun x hx => by simp [h3 x hx]
  have i1 : Integrable fun x : E3 => fderiv ℝ (fun z : E3 => (𝕊(z, y, e))⁻¹) x v * φ x :=
    i0.neg.congr (ae_of_all _ hk)
  have i2 := cont_int (cont1 hφ v y he) R fun x hx => by simp [h4 x hx]
  have c3 : Continuous fun x : E3 => (𝕊(x, y, e))⁻¹ * φ x :=
    ((reg_cont y e).inv₀ fun x => reg_ne x y he).mul (c1 hφ).continuous
  have i3 := cont_int c3 R fun x hx => by simp [h3 x hx]
  refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
    (f := fun z : E3 => (𝕊(z, y, e))⁻¹) (g := φ) (v := v) i1 i2 i3
    (fun x _ => (reg_deriv v y x he).1) (fun x _ => (c1 hφ).differentiable one_ne_zero x)).trans ?_
  rw [← integral_neg]
  refine ic fun x => ?_
  rw [← hk x, neg_neg]

private lemma meas1 (hφ : IsTest φ) (v : E3) :
    Measurable fun q : E3 × E3 => 𝕁(φ, v, q.1, q.2) := by
  have h2 : Continuous fun q : E3 × E3 => fderiv ℝ φ q.1 v :=
    ((cD hφ).comp continuous_fst).clm_apply continuous_const
  exact h2.measurable.div (by fun_prop)

private lemma meas2 (hφ : IsTest φ) (v : E3) :
    Measurable fun q : E3 × E3 => ℍ(φ, v, q.1, q.2) := by
  have h2 : Continuous fun q : E3 × E3 => ⟪q.1 - q.2, v⟫ := by fun_prop
  exact (((c1 hφ).continuous.comp continuous_fst).mul h2).measurable.div (by fun_prop)

private lemma bound1 (h2 : ∀ x v, |fderiv ℝ φ x v| ≤ C * ‖v‖) (v x y : E3) :
    |𝕁(φ, v, x, y)| ≤ C * ‖v‖ * (‖x - y‖⁻¹) ^ 1 := by
  rw [abs_div, abs_norm, pow_one, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h2 x v) (inv_nonneg.2 (norm_nonneg _))

private lemma bound2 (hC : 0 ≤ C) (h1 : ∀ x, |φ x| ≤ C) (v x y : E3) :
    |ℍ(φ, v, x, y)| ≤ C * ‖v‖ * (‖x - y‖⁻¹) ^ 2 := by
  refine cube_bound (norm_nonneg _) ?_
  rw [abs_mul]
  refine (mul_le_mul (h1 x) (abs_real_inner_le_norm _ _) (abs_nonneg _) hC).trans (le_of_eq ?_)
  ring

private lemma kernel_ibp (hφ : IsTest φ) (v y : E3) :
    ∫ x, 𝕁(φ, v, x, y) = ∫ x, ℍ(φ, v, x, y) := by
  obtain ⟨C, R, hC, h1, h2, h3, h4⟩ := bounds hφ
  have i1 : Integrable fun x : E3 => 𝕁(φ, v, x, y) :=
    weighted (k := fun x y : E3 => 𝕁(φ, v, x, y)) (R := R) (meas1 hφ v) (by norm_num)
      (bound1 h2 v) (fun x y hx => by simp [h4 x hx]) y
  have i2 : Integrable fun x : E3 => ℍ(φ, v, x, y) :=
    weighted (k := fun x y : E3 => ℍ(φ, v, x, y)) (R := R) (meas2 hφ v) le_rfl
      (bound2 hC h1 v) (fun x y hx => by simp [h3 x hx]) y
  have he : ∀ n : ℕ, (0 : ℝ) < 𝕖(n) := fun n => by positivity
  have hne : ∀ᵐ x : E3, 0 < ‖x - y‖ := by
    have h : ({y}ᶜ : Set E3) ∈ ae (volume : Measure E3) :=
      compl_mem_ae_iff.2 (measure_singleton y)
    filter_upwards [h] with x hx
    exact norm_pos_iff.2 (sub_ne_zero.2 (Set.mem_compl_singleton_iff.1 hx))
  have t1 : Tendsto (fun n : ℕ => ∫ x : E3, (𝕊(x, y, (𝕖(n))))⁻¹ * fderiv ℝ φ x v) atTop
      (𝓝 (∫ x, 𝕁(φ, v, x, y))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (cont1 hφ v y (he n)).aestronglyMeasurable) i1.abs (fun n => ?_) ?_
    · filter_upwards [hne] with x hx
      exact dom1 hx (le_reg (norm_nonneg _) _)
    · filter_upwards [hne] with x hx
      exact lim1 hx _
  have t2 : Tendsto (fun n : ℕ => ∫ x : E3, ⟪x - y, v⟫ / 𝕊(x, y, (𝕖(n))) ^ 3 * φ x) atTop
      (𝓝 (∫ x, ℍ(φ, v, x, y))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => (cont2 hφ v y (he n)).aestronglyMeasurable) i2.abs (fun n => ?_) ?_
    · filter_upwards [hne] with x hx
      exact dom2 hx (le_reg (norm_nonneg _) _)
    · filter_upwards [hne] with x hx
      exact lim2 hx _ _
  exact tendsto_nhds_unique t1 (t2.congr fun n => (reg_ibp hφ v y (he n)).symm)

private lemma field_inner (G : ℝ) (ρ φ : E3 → ℝ) (v x : E3)
    (hx : Integrable fun y => 𝕂(ρ y, x, y)) :
    ⟪gravField G ρ x, v⟫ * φ x = -G * ∫ y, ρ y * ℍ(φ, v, x, y) := by
  have e1 : ⟪∫ y, 𝕂(ρ y, x, y), v⟫ = ∫ y, ⟪v, 𝕂(ρ y, x, y)⟫ :=
    (real_inner_comm _ _).trans (integral_inner (𝕜 := ℝ) hx v).symm
  have e2 : ∫ y, ρ y * ℍ(φ, v, x, y) = (∫ y, ⟪v, 𝕂(ρ y, x, y)⟫) * φ x := by
    rw [← integral_mul_const]
    refine ic fun y => ?_
    rw [real_inner_smul_right, real_inner_comm]
    ring
  show ⟪-G • ∫ y, 𝕂(ρ y, x, y), v⟫ * φ x = _
  rw [real_inner_smul_left, e1, e2, mul_assoc]

theorem gravPotential_weakGrad (G : ℝ) {ρ : E3 → ℝ} (hρ : Integrable ρ) {φ : E3 → ℝ} (hφ : IsTest φ) (v : E3) :
    ∫ x, gravPotential G ρ x * fderiv ℝ φ x v = ∫ x, ⟪gravField G ρ x, v⟫ * φ x := by
  obtain ⟨C, R, hC, h1, h2, h3, h4⟩ := bounds hφ
  have hT1 := weighted_prod hρ (k := fun x y : E3 => 𝕁(φ, v, x, y)) (R := R) (meas1 hφ v)
    (by norm_num) (bound1 h2 v) (fun x y hx => by simp [h4 x hx])
  have hT2 := weighted_prod hρ (k := fun x y : E3 => ℍ(φ, v, x, y)) (R := R) (meas2 hφ v)
    le_rfl (bound2 hC h1 v) (fun x y hx => by simp [h3 x hx])
  have swap : ∫ x, ∫ y, ρ y * 𝕁(φ, v, x, y) = ∫ x, ∫ y, ρ y * ℍ(φ, v, x, y) := by
    refine (integral_integral_swap hT1).trans
      (Eq.trans (ic fun y => ?_) (integral_integral_swap hT2).symm)
    rw [integral_const_mul, integral_const_mul, kernel_ibp hφ v y]
  have lhs : ∫ x, gravPotential G ρ x * fderiv ℝ φ x v =
      ∫ x, -G * ∫ y, ρ y * 𝕁(φ, v, x, y) := by
    refine ic fun x => ?_
    have h : ∫ y, ρ y * 𝕁(φ, v, x, y) = (∫ y, ρ y / ‖x - y‖) * fderiv ℝ φ x v := by
      rw [← integral_mul_const]
      refine ic fun y => ?_
      ring
    show (-G * ∫ y, ρ y / ‖x - y‖) * fderiv ℝ φ x v = _
    rw [h, mul_assoc]
  have rhs : ∫ x, ⟪gravField G ρ x, v⟫ * φ x = ∫ x, -G * ∫ y, ρ y * ℍ(φ, v, x, y) := by
    refine integral_congr_ae ?_
    filter_upwards [(grav_integrable G hρ).2.1] with x hx
    exact field_inner G ρ φ v x hx
  rw [lhs, rhs, integral_const_mul, integral_const_mul, swap]

theorem gravField_add (G : ℝ) {ρ₁ ρ₂ : E3 → ℝ} (h₁ : Integrable ρ₁) (h₂ : Integrable ρ₂) :
    ∀ᵐ x, gravField G (fun y => ρ₁ y + ρ₂ y) x = gravField G ρ₁ x + gravField G ρ₂ x := by
  filter_upwards [(grav_integrable G h₁).2.1, (grav_integrable G h₂).2.1] with x hx₁ hx₂
  have h : ∫ y, 𝕂((ρ₁ y + ρ₂ y), x, y) = (∫ y, 𝕂(ρ₁ y, x, y)) + ∫ y, 𝕂(ρ₂ y, x, y) := by
    rw [← integral_add hx₁ hx₂]
    refine ic fun y => ?_
    rw [add_div, add_smul]
  show -G • ∫ y, 𝕂((ρ₁ y + ρ₂ y), x, y) =
    (-G • ∫ y, 𝕂(ρ₁ y, x, y)) + -G • ∫ y, 𝕂(ρ₂ y, x, y)
  rw [h, smul_add]

end MagneticThreshold

end
