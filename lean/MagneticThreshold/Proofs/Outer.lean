/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.LevelSet
public import MagneticThreshold.Proofs.BallWorst

/-! # Theorem 2: clouds in an outer field -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private theorem square_le_of_linear {Y p q : ℝ}
    (hY : Y ^ 2 ≤ p * Y + q) :
    Y ^ 2 ≤ p ^ 2 + 2 * q := by
  nlinarith [sq_nonneg (Y - p)]

private theorem le_add_of_radius_bounds {w e a d C : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hsq : C ^ 2 = 4 * a * d)
    (hw : ∀ R : ℝ, 0 < R → w ≤ e + a * R + d / R) :
    w ≤ e + C := by
  by_contra h
  have hzC : C < w - e := by linarith
  have hz : 0 < w - e := lt_of_le_of_lt hC hzC
  by_cases haz : a = 0
  · let R : ℝ := (d + 1) / (w - e)
    have hR : 0 < R := div_pos (by linarith) hz
    have hb := hw R hR
    have hdiv : w - e ≤ d / R := by
      rw [haz, zero_mul, add_zero] at hb
      linarith only [hb]
    have hprod : (w - e) * R ≤ d := (le_div_iff₀ hR).mp hdiv
    have hcancel : (w - e) * R = d + 1 := by
      dsimp [R]
      field_simp [ne_of_gt hz] <;> ring
    linarith only [hprod, hcancel]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    let R : ℝ := (w - e) / (2 * a)
    have hR : 0 < R := div_pos hz (by positivity)
    have hb := hw R hR
    have hdiv : w - e - a * R ≤ d / R := by
      linarith only [hb]
    have hprod : (w - e - a * R) * R ≤ d :=
      (le_div_iff₀ hR).mp hdiv
    have hid : 4 * a * ((w - e - a * R) * R) = (w - e) ^ 2 := by
      dsimp [R]
      field_simp [haz] <;> ring
    have hsq' : (w - e) ^ 2 ≤ 4 * a * d := by
      rw [← hid]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hdiff : 0 < (w - e - C) * (w - e + C) :=
      mul_pos (sub_pos.mpr hzC) (by linarith only [hz, hC])
    nlinarith only [hsq', hsq, hdiff]

private theorem outerConst_square {G lam B₀ M : ℝ}
    (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀) (hM : 0 ≤ M) :
    (outerConst G lam B₀ M) ^ 2 =
      4 * (lam * √G * B₀ * M) * (G * M ^ 2 / 2) := by
  have hGpow : (G ^ (3 / 4 : ℝ)) ^ 2 = G * √G := by
    calc
      (G ^ (3 / 4 : ℝ)) ^ 2 =
          (G ^ (3 / 4 : ℝ)) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = G ^ ((3 / 4 : ℝ) * 2) :=
        (Real.rpow_mul hG.le _ _).symm
      _ = G ^ ((1 : ℝ) + 1 / 2) := by
        congr 1 <;> norm_num
      _ = G * √G := by
        rw [Real.rpow_add hG, Real.rpow_one, Real.sqrt_eq_rpow]
  have hMpow : (M ^ (3 / 2 : ℝ)) ^ 2 = M ^ 3 := by
    calc
      (M ^ (3 / 2 : ℝ)) ^ 2 =
          (M ^ (3 / 2 : ℝ)) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      _ = M ^ ((3 / 2 : ℝ) * 2) :=
        (Real.rpow_mul hM _ _).symm
      _ = M ^ ((3 : ℕ) : ℝ) := by
        congr 1 <;> norm_num
      _ = M ^ 3 := Real.rpow_natCast _ 3
  have h2lam : 0 ≤ 2 * lam := by positivity
  simp only [outerConst, mul_pow]
  rw [Real.sq_sqrt h2lam, hGpow, Real.sq_sqrt hB₀, hMpow]
  ring

private theorem outer_field_zero_of_mass_zero
    {G : ℝ} {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hM : (∫ x, ρ x) = 0) :
    gravField G ρ = 0 := by
  have hz : ρ =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall hρ.nonneg) hρ.integrable).mp hM
  funext x
  change -G • (∫ y, (ρ y / ‖x - y‖ ^ 3) • (x - y)) = (0 : E3)
  have hz' :
      (fun y => (ρ y / ‖x - y‖ ^ 3) • (x - y)) =ᵐ[volume]
        (fun _ : E3 => (0 : E3)) := by
    filter_upwards [hz] with y hy
    change ρ y = 0 at hy
    simp [hy]
  rw [integral_congr_ae hz']
  simp

private theorem outer_integral_cauchy_schwarz
    {μ : Measure E3} {f g : E3 → ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
      (∫ x, f x * g x ∂μ) ≤
        √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hfg : Integrable (fun x => f x * g x) μ := by
    apply (hf2.add hg2).mono' (hf.mul hg)
    exact Filter.Eventually.of_forall fun x => by
      change ‖f x * g x‖ ≤ f x ^ 2 + g x ^ 2
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;>
        nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x - g x)]
  let F : ℝ := ∫ x, f x ^ 2 ∂μ
  let H : ℝ := ∫ x, f x * g x ∂μ
  let K : ℝ := ∫ x, g x ^ 2 ∂μ
  have hF : 0 ≤ F := integral_nonneg fun x => sq_nonneg (f x)
  have hK : 0 ≤ K := integral_nonneg fun x => sq_nonneg (g x)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * F - 2 * t * H + K := by
    dsimp only [F, H, K]
    calc
      0 ≤ ∫ x, t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x) + g x ^ 2 ∂μ := by
        apply integral_nonneg
        intro x
        change (0 : ℝ) ≤ t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x) + g x ^ 2
        nlinarith [sq_nonneg (t * f x - g x)]
      _ = t ^ 2 * (∫ x, f x ^ 2 ∂μ) -
          2 * t * (∫ x, f x * g x ∂μ) + ∫ x, g x ^ 2 ∂μ := by
        have hadd :=
          integral_add
            ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2
        have hsub :=
          integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
        simp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
        rw [hadd, hsub, integral_const_mul, integral_const_mul]
  have hHK : H ^ 2 ≤ F * K := by
    by_cases hFzero : F = 0
    · have hHzero : H = 0 := by
        by_contra hHne
        have ht := hquad ((K + 1) / (2 * H))
        have hid : 2 * ((K + 1) / (2 * H)) * H = K + 1 := by
          field_simp [hHne] <;> ring
        rw [hFzero, mul_zero, hid] at ht
        linarith
      simp [hHzero, hFzero]
    · have ht := hquad (H / F)
      have hid :
          F * ((H / F) ^ 2 * F - 2 * (H / F) * H + K) =
            F * K - H ^ 2 := by
        field_simp [hFzero] <;> ring
      have hnonneg := mul_nonneg hF ht
      rw [hid] at hnonneg
      linarith
  have hroot : (√F * √K) ^ 2 = F * K := by
    rw [mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hK]
  have hroot0 : 0 ≤ √F * √K :=
    mul_nonneg (Real.sqrt_nonneg F) (Real.sqrt_nonneg K)
  have hresult : H ≤ √F * √K := by
    by_contra hn
    have hlt : √F * √K < H := lt_of_not_ge hn
    have hp : 0 < (H - √F * √K) * (H + √F * √K) :=
      mul_pos (sub_pos.mpr hlt) (by linarith only [hlt, hroot0])
    nlinarith only [hHK, hroot, hp]
  exact ⟨hfg, hresult⟩

private theorem outer_low_cut_bound₀ {G : ℝ} (hG : 0 < G)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hu : AEStronglyMeasurable (fun x => -gravPotential G ρ x) volume)
    {c : ℝ} (hc : 0 < c)
    (hS : NullMeasurableSet {x | -gravPotential G ρ x < c} volume) :
    (∫ x in {x | -gravPotential G ρ x < c}, ‖gravField G ρ x‖ ^ 2) ≤
      4 * Real.pi * G * (∫ x, ρ x) * c := by
  classical
  let S : Set E3 := {x | -gravPotential G ρ x < c}
  have hg : AEStronglyMeasurable (gravField G ρ) volume :=
    (gravField_memLp G hρ.integrable hρ.memLp).aestronglyMeasurable
  have hcut : AEStronglyMeasurable (S.indicator (gravField G ρ)) volume :=
    hg.indicator₀ hS
  have hmin :
      AEStronglyMeasurable (fun x => min (-gravPotential G ρ x) c) volume :=
    (hu.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have hv :
      HasDirichletGrad (fun x => min (-gravPotential G ρ x) c)
        (S.indicator (gravField G ρ)) :=
    (grav_dirichlet G hρ.integrable hρ.memLp).min_const hu hg hc
  obtain ⟨hi, hp⟩ :=
    grav_pairing G hρ.integrable hρ.memLp hv hmin hcut
  have hpoint (x : E3) :
      S.indicator (fun y => ‖gravField G ρ y‖ ^ 2) x =
        ⟪gravField G ρ x, S.indicator (gravField G ρ) x⟫ := by
    by_cases hx : x ∈ S <;> simp [hx, real_inner_self_eq_norm_sq]
  calc
    (∫ x in S, ‖gravField G ρ x‖ ^ 2) =
        ∫ x, S.indicator (fun y => ‖gravField G ρ y‖ ^ 2) x :=
      (integral_indicator₀ hS).symm
    _ = ∫ x, ⟪gravField G ρ x, S.indicator (gravField G ρ) x⟫ :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = 4 * Real.pi * G * ∫ x, ρ x * min (-gravPotential G ρ x) c := hp
    _ ≤ 4 * Real.pi * G * ∫ x, ρ x * c := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono hi (hρ.integrable.mul_const c)
        (fun x => mul_le_mul_of_nonneg_left (min_le_right _ _) (hρ.nonneg x))
    _ = 4 * Real.pi * G * (∫ x, ρ x) * c := by
      rw [integral_mul_const]
      ring

private theorem outer_low_cut_bound {G : ℝ} (hG : 0 < G)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hu : AEStronglyMeasurable (fun x => -gravPotential G ρ x) volume)
    {c : ℝ} (hc : 0 < c)
    (hS : MeasurableSet {x | -gravPotential G ρ x < c}) :
    (∫ x in {x | -gravPotential G ρ x < c}, ‖gravField G ρ x‖ ^ 2) ≤
      4 * Real.pi * G * (∫ x, ρ x) * c := by
  exact outer_low_cut_bound₀ hG hρ hu hc hS.nullMeasurableSet

private theorem outer_integrable_inner_of_bound
    {F V b : E3 → E3} {A K : ℝ}
    (hF : AEStronglyMeasurable F volume)
    (hV₁ : Integrable V) (hV₂ : MemLp V 2 volume)
    (hb : MemLp b 2 volume)
    (hbound : ∀ᵐ x, ‖F x‖ ≤ A + K * ‖b x‖) :
    Integrable (fun x => ⟪F x, V x⟫) := by
  have hb₂ : Integrable (fun x => ‖b x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  have hV₂int : Integrable (fun x => ‖V x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hV₂.aestronglyMeasurable).mp hV₂
  obtain ⟨hprod, _⟩ :=
    outer_integral_cauchy_schwarz
      hb.aestronglyMeasurable.norm hV₂.aestronglyMeasurable.norm
      hb₂ hV₂int
  apply ((hV₁.norm.const_mul A).add (hprod.const_mul K)).mono'
    (hF.inner hV₂.aestronglyMeasurable)
  filter_upwards [hbound] with x hx
  change ‖⟪F x, V x⟫‖ ≤ A * ‖V x‖ + K * (‖b x‖ * ‖V x‖)
  rw [Real.norm_eq_abs]
  calc
    |⟪F x, V x⟫| ≤ ‖F x‖ * ‖V x‖ := abs_real_inner_le_norm _ _
    _ ≤ (A + K * ‖b x‖) * ‖V x‖ :=
      mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = A * ‖V x‖ + K * (‖b x‖ * ‖V x‖) := by ring

private theorem outer_weak_div_test_cutoff
    {v : E3 → ℝ} {V F b : E3 → E3} {f : E3 → ℝ} {A K : ℝ}
    (hv : HasDirichletGrad v V)
    (hv₁ : Integrable v) (hv₂ : MemLp v 2 volume)
    (hV₁ : Integrable V) (hb : MemLp b 2 volume)
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hbound : ∀ᵐ x, ‖F x‖ ≤ A + K * ‖b x‖)
    (hf : MemLp f (6 / 5) volume) (hdiv : HasWeakDiv F f) :
    (∫ x, ⟪F x, V x⟫) = -(∫ x, f x * v x) := by
  have hmem := hv.memLp hv₁.aestronglyMeasurable hV₁.aestronglyMeasurable
  have hpair : Integrable (fun x => ⟪F x, V x⟫) :=
    outer_integrable_inner_of_bound hdiv.1.aestronglyMeasurable
      hV₁ hmem.2 hb hbound
  have hFm := hdiv.1.aestronglyMeasurable
  let bump : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  let χ : ℕ → E3 → ℝ := fun n x => bump ((n + 1 : ℝ)⁻¹ • x)
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hχt : ∀ n, IsTest (χ n) := by
    intro n
    refine ⟨bump.contDiff.comp (contDiff_const_smul _), ?_⟩
    exact bump.hasCompactSupport.comp_smul (inv_pos.2 (hn n)).ne'
  have hχ₀ : ∀ n x, 0 ≤ χ n x := fun n x => bump.nonneg
  have hχ₁ : ∀ n x, χ n x ≤ 1 := fun n x => bump.le_one
  have hχlim : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hnx
    have h1 : ‖x‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnx)
    refine (bump.one_of_mem_closedBall ?_).symm
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hn n), inv_mul_le_iff₀ (hn n)]
    change ‖x‖ ≤ ((n : ℝ) + 1) * 1
    linarith
  have hbc : Continuous (fderiv ℝ bump) := (bump.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ := (bump.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hbc
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hχd : ∀ n x, fderiv ℝ (χ n) x = ((n : ℝ) + 1)⁻¹ • fderiv ℝ bump (((n : ℝ) + 1)⁻¹ • x) := by
    intro n x
    exact fderiv_comp_smul _
  have hχdb : ∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ D * (1 / ((n : ℝ) + 1)) := by
    intro n x
    rw [hχd, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hn n), mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (hD _) (inv_pos.2 (hn n)).le
  have hχc : ∀ n, Continuous (χ n) := fun n => (hχt n).1.continuous
  have hχdc : ∀ n, Continuous (fderiv ℝ (χ n)) := fun n => (hχt n).1.continuous_fderiv (by simp)
  have hDFm : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (χ n) x (F x)) volume := fun n =>
    (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).aestronglyMeasurable_comp₂ hFm (hχdc n).aestronglyMeasurable
  -- the cut-off field and its divergence
  have hF₂ : ∀ n, MemLp (fun x => χ n x • F x) 2 volume := by
    intro n
    refine ((((hχc n).memLp_of_hasCompactSupport (hχt n).2).const_mul A).add (hb.norm.const_mul K)).mono' ((hχc n).aestronglyMeasurable.smul hFm) ?_
    filter_upwards [hbound] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ₀ n x)]
    have h1 := mul_le_mul_of_nonneg_left hx (hχ₀ n x)
    have h2 : χ n x * (K * ‖b x‖) ≤ K * ‖b x‖ := mul_le_of_le_one_left (by positivity) (hχ₁ n x)
    simp only [Pi.add_apply]
    nlinarith
  have hG : ∀ n, MemLp (fun x => fderiv ℝ (χ n) x (F x)) (6 / 5) volume := by
    intro n
    have h1 : MemLp (fun x => fderiv ℝ (χ n) x (F x)) 2 volume := by
      have h2 : MemLp (fun x => ‖fderiv ℝ (χ n) x‖) 2 volume := (hχdc n).norm.memLp_of_hasCompactSupport ((hχt n).2.fderiv (𝕜 := ℝ)).norm
      refine ((h2.const_mul A).add (hb.norm.const_mul (D * (1 / ((n : ℝ) + 1)) * K))).mono' (hDFm n) ?_
      filter_upwards [hbound] with x hx
      refine ((fderiv ℝ (χ n) x).le_opNorm _).trans ?_
      have h3 := mul_le_mul_of_nonneg_left hx (norm_nonneg (fderiv ℝ (χ n) x))
      have h4 : ‖fderiv ℝ (χ n) x‖ * (K * ‖b x‖) ≤ D * (1 / ((n : ℝ) + 1)) * (K * ‖b x‖) := mul_le_mul_of_nonneg_right (hχdb n x) (by positivity)
      simp only [Pi.add_apply]
      nlinarith
    have hsupp : HasCompactSupport (fderiv ℝ (χ n)) := (hχt n).2.fderiv (𝕜 := ℝ)
    refine h1.mono_exponent_of_measure_support_ne_top (s := tsupport (fderiv ℝ (χ n))) (fun x hx => ?_) hsupp.isCompact.measure_lt_top.ne ?_
    · rw [image_eq_zero_of_notMem_tsupport hx]
      rfl
    · refine ENNReal.div_le_of_le_mul ?_
      norm_num
  have hf₂ : ∀ n, MemLp (fun x => χ n x * f x) (6 / 5) volume := by
    intro n
    refine hf.mono ((hχc n).aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχ₀ n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ n x)
  have hint₁ : ∀ {φ : E3 → ℝ}, IsTest φ → Integrable fun x => fderiv ℝ φ x (F x) := by
    intro φ hφ
    have hc : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
    have h1 : Integrable fun x => ‖fderiv ℝ φ x‖ • F x :=
      hdiv.1.integrable_smul_left_of_hasCompactSupport hc.norm (hφ.2.fderiv (𝕜 := ℝ)).norm
    refine h1.mono ((ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).aestronglyMeasurable_comp₂ hFm hc.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_smul, norm_norm]
    exact (fderiv ℝ φ x).le_opNorm _
  have hdivn : ∀ n, HasWeakDiv (fun x => χ n x • F x) fun x => χ n x * f x + fderiv ℝ (χ n) x (F x) := by
    intro n
    have hp : (1 : ℝ≥0∞) ≤ 6 / 5 := by
      rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      norm_num
    refine ⟨(hF₂ n).locallyIntegrable one_le_two, ((hf₂ n).add (hG n)).locallyIntegrable hp, fun φ hφ => ?_⟩
    have hprod : IsTest fun x => χ n x * φ x := ⟨(hχt n).1.mul hφ.1, (hχt n).2.mul_right⟩
    have h1 := hdiv.2.2 _ hprod
    have h2 : ∀ x, fderiv ℝ (fun x => χ n x * φ x) x (F x) = fderiv ℝ φ x (χ n x • F x) + φ x * fderiv ℝ (χ n) x (F x) := by
      intro x
      have h3 := fderiv_fun_mul ((hχt n).1.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)
      rw [h3]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul]
    have h4 : Integrable fun x => φ x * fderiv ℝ (χ n) x (F x) := by
      obtain ⟨Cφ, hCφ⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
      exact (hint₁ (hχt n)).bdd_mul hφ.1.continuous.aestronglyMeasurable (ae_of_all _ hCφ)
    have h5 : Integrable fun x => fderiv ℝ φ x (χ n x • F x) := by
      refine ((hint₁ hprod).sub h4).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, h2 x]
      ring
    have h6 : Integrable fun x => f x * (χ n x * φ x) := hdiv.2.1.integrable_smul_right_of_hasCompactSupport hprod.1.continuous hprod.2
    simp_rw [h2] at h1
    rw [integral_add h5 h4] at h1
    have h7 : ∫ x, (χ n x * f x + fderiv ℝ (χ n) x (F x)) * φ x = (∫ x, f x * (χ n x * φ x)) + ∫ x, φ x * fderiv ℝ (χ n) x (F x) := by
      rw [← integral_add h6 h4]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      ring
    rw [h7]
    linarith
  have hvG : ∀ n, Integrable fun x => fderiv ℝ (χ n) x (F x) * v x := by
    intro n
    have hbd : Integrable fun x => D * (1 / ((n : ℝ) + 1)) * (A * ‖v x‖ + K * (‖b x‖ * ‖v x‖)) :=
      ((hv₁.norm.const_mul A).add ((hb.norm.integrable_mul hv₂.norm).const_mul K)).const_mul _
    refine hbd.mono' ((hDFm n).mul hv₁.aestronglyMeasurable) ?_
    filter_upwards [hbound] with x hx
    rw [norm_mul]
    have h1 : ‖fderiv ℝ (χ n) x (F x)‖ ≤ D * (1 / ((n : ℝ) + 1)) * (A + K * ‖b x‖) :=
      ((fderiv ℝ (χ n) x).le_opNorm _).trans (mul_le_mul (hχdb n x) hx (norm_nonneg _) (by positivity))
    calc ‖fderiv ℝ (χ n) x (F x)‖ * ‖v x‖ ≤ D * (1 / ((n : ℝ) + 1)) * (A + K * ‖b x‖) * ‖v x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := by ring
  have hEq : ∀ n, ∫ x, χ n x * ⟪F x, V x⟫ = -((∫ x, χ n x * (f x * v x)) + ∫ x, fderiv ℝ (χ n) x (F x) * v x) := by
    intro n
    have hm₂ := hv.integral_eq hv₁.aestronglyMeasurable hV₁.aestronglyMeasurable (hF₂ n) ((hf₂ n).add (hG n)) (hdivn n)
    have hz : HasDirichletGrad v V := hv
    have hfv : Integrable fun x => χ n x * (f x * v x) := by
      have h1 := (hv.integral_eq hv₁.aestronglyMeasurable hV₁.aestronglyMeasurable (F := fun x => χ n x • F x) (hF₂ n) ((hf₂ n).add (hG n)) (hdivn n)).2.1
      have h2 : Integrable fun x => fderiv ℝ (χ n) x (F x) * v x := hvG n
      refine (h1.sub h2).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [← integral_add hfv (hvG n)]
    have h3 := hm₂.2.2
    simp only [real_inner_smul_left] at h3
    rw [h3]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hfv : Integrable fun x => f x * v x := by
    have h65 : ENNReal.HolderTriple (6 / 5) 6 1 := ⟨by
      rw [ENNReal.inv_div (by simp) (by simp), inv_one, ← one_div, ENNReal.div_add_div_same]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)⟩
    exact (memLp_one_iff_integrable.1 (hmem.1.mul hf)).congr (ae_of_all _ fun x => mul_comm _ _)
  have hbv : Integrable fun x => ‖b x‖ * ‖v x‖ := hb.norm.integrable_mul hv₂.norm
  have hlim₁ : Tendsto (fun n => ∫ x, χ n x * ⟪F x, V x⟫) atTop (𝓝 (∫ x, ⟪F x, V x⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖⟪F x, V x⟫‖) (fun n => (hχc n).aestronglyMeasurable.mul hpair.aestronglyMeasurable) hpair.norm
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs (χ n x), abs_of_nonneg (hχ₀ n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ n x)
    · simpa using (hχlim x).mul_const ⟪F x, V x⟫
  have hlim₂ : Tendsto (fun n => ∫ x, χ n x * (f x * v x)) atTop (𝓝 (∫ x, f x * v x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x * v x‖) (fun n => (hχc n).aestronglyMeasurable.mul hfv.aestronglyMeasurable) hfv.norm
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs (χ n x), abs_of_nonneg (hχ₀ n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ n x)
    · simpa using (hχlim x).mul_const (f x * v x)
  have hlim₃ : Tendsto (fun n => ∫ x, fderiv ℝ (χ n) x (F x) * v x) atTop (𝓝 0) := by
    have hbd : Integrable fun x => A * ‖v x‖ + K * (‖b x‖ * ‖v x‖) := (hv₁.norm.const_mul A).add (hbv.const_mul K)
    refine squeeze_zero_norm (a := fun n : ℕ => D * (1 / ((n : ℝ) + 1)) * ∫ x, (A * ‖v x‖ + K * (‖b x‖ * ‖v x‖))) (fun n => ?_) ?_
    · rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hbd.const_mul _) ?_
      filter_upwards [hbound] with x hx
      rw [norm_mul]
      have h1 : ‖fderiv ℝ (χ n) x (F x)‖ ≤ D * (1 / ((n : ℝ) + 1)) * (A + K * ‖b x‖) :=
        ((fderiv ℝ (χ n) x).le_opNorm _).trans (mul_le_mul (hχdb n x) hx (norm_nonneg _) (by positivity))
      calc ‖fderiv ℝ (χ n) x (F x)‖ * ‖v x‖ ≤ D * (1 / ((n : ℝ) + 1)) * (A + K * ‖b x‖) * ‖v x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = _ := by ring
    · have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D).mul_const (∫ x, (A * ‖v x‖ + K * (‖b x‖ * ‖v x‖)))
      simpa using h1
  have h1 := tendsto_nhds_unique (hlim₁.congr hEq) (hlim₂.add hlim₃).neg
  rw [h1, add_zero]

private theorem outer_high_cut_weak_testing
    {G lam B₀ : ℝ}
    (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀)
    {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume)
    (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h)
    (hsup : ∀ᵐ x, |h x| ≤ √G * lam)
    {c : ℝ} (hc : 0 < c)
    (hvol : volume {x | c ≤ -gravPotential G ρ x} < (∞ : ℝ≥0∞))
    (hlocal : IntegrableOn (gravField G ρ) {x | c ≤ -gravPotential G ρ x})
    (hρφ : Integrable (fun x => ρ x * max (-gravPotential G ρ x - c) 0))
    (hpair : IntegrableOn
      (fun x => h x * ⟪Bext x + b x, gravField G ρ x⟫)
      {x | c ≤ -gravPotential G ρ x}) :
    (∫ x in {x | c ≤ -gravPotential G ρ x},
      h x * ⟪Bext x + b x, gravField G ρ x⟫) =
      -(4 * Real.pi * G *
        ∫ x, ρ x * max (-gravPotential G ρ x - c) 0) := by
  classical
  let S : Set E3 := {x | c ≤ -gravPotential G ρ x}
  let φ : E3 → ℝ := fun x => max (-gravPotential G ρ x - c) 0
  have hu : AEStronglyMeasurable (fun x => -gravPotential G ρ x) volume :=
    (grav_integrable G hρ.integrable).2.2.1.aestronglyMeasurable.neg
  have hS : NullMeasurableSet S volume :=
    aestronglyMeasurable_const.nullMeasurableSet_le hu
  have hg : MemLp (gravField G ρ) 2 volume :=
    gravField_memLp G hρ.integrable hρ.memLp
  have hφ : AEStronglyMeasurable φ volume :=
    ((hu.aemeasurable.sub aemeasurable_const).max
      aemeasurable_const).aestronglyMeasurable
  have hV : AEStronglyMeasurable (S.indicator (gravField G ρ)) volume :=
    hg.aestronglyMeasurable.indicator₀ hS
  have hv : HasDirichletGrad φ (S.indicator (gravField G ρ)) :=
    (grav_dirichlet G hρ.integrable hρ.memLp).above
      hu hg.aestronglyMeasurable hc
  have hφ₆ : MemLp φ 6 volume := (hv.memLp hφ hV).1
  have hzero : ∀ x ∉ S, φ x = 0 := by
    intro x hx
    have hx' : -gravPotential G ρ x < c := by
      change ¬ c ≤ -gravPotential G ρ x at hx
      exact lt_of_not_ge hx
    exact max_eq_right (by linarith)
  have hφ₁ : MemLp φ 1 volume :=
    hφ₆.mono_exponent_of_measure_support_ne_top
      hzero hvol.ne (by norm_num)
  have hφ₂ : MemLp φ 2 volume :=
    hφ₆.mono_exponent_of_measure_support_ne_top
      hzero hvol.ne (by norm_num)
  have hφint : Integrable φ :=
    memLp_one_iff_integrable.mp hφ₁
  have hVint : Integrable (S.indicator (gravField G ρ)) :=
    memLp_one_iff_integrable.mp
      ((memLp_indicator_iff_restrict hS).mpr
        (memLp_one_iff_integrable.mpr hlocal))
  have hf : MemLp (fun x => 4 * Real.pi * G * ρ x) (6 / 5) volume := by
    change MemLp ((4 * Real.pi * G) • ρ) (6 / 5) volume
    exact hρ.memLp.const_smul (4 * Real.pi * G)
  have hK : 0 ≤ √G * lam :=
    mul_nonneg (Real.sqrt_nonneg G) hlam
  have hbound :
      ∀ᵐ x, ‖h x • (Bext x + b x)‖ ≤
        (√G * lam) * B₀ + (√G * lam) * ‖b x‖ := by
    filter_upwards [hext, hsup] with x hx hy
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |h x| * ‖Bext x + b x‖ ≤
          (√G * lam) * (B₀ + ‖b x‖) :=
        mul_le_mul hy
          ((norm_add_le _ _).trans (add_le_add hx le_rfl))
          (norm_nonneg _) hK
      _ = (√G * lam) * B₀ + (√G * lam) * ‖b x‖ := by ring
  have htest :
      (∫ x, ⟪h x • (Bext x + b x), S.indicator (gravField G ρ) x⟫) =
        -(∫ x, (4 * Real.pi * G * ρ x) * φ x) := by
    by_cases hF₂ : MemLp (fun x => h x • (Bext x + b x)) 2 volume
    · exact (hv.integral_eq hφ hV hF₂ hf hh.div_eq).2.2
    · exact outer_weak_div_test_cutoff hv hφint hφ₂ hVint hb
        (mul_nonneg hK hB₀) hK hbound hf hh.div_eq
  calc
    (∫ x in S, h x * ⟪Bext x + b x, gravField G ρ x⟫) =
        ∫ x, S.indicator
          (fun y => h y * ⟪Bext y + b y, gravField G ρ y⟫) x :=
      (integral_indicator₀ hS).symm
    _ = ∫ x, ⟪h x • (Bext x + b x), S.indicator (gravField G ρ) x⟫ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, real_inner_smul_left]
        · simp [hx]
    _ = -(∫ x, (4 * Real.pi * G * ρ x) * φ x) := htest
    _ = -(4 * Real.pi * G * ∫ x, ρ x * φ x) := by
      have hid :
          (fun x => (4 * Real.pi * G * ρ x) * φ x) =
            (fun x => (4 * Real.pi * G) * (ρ x * φ x)) := by
        funext x
        ring
      rw [hid, integral_const_mul]

private theorem outer_high_cut_loading_pairing
    {G lam B₀ : ℝ}
    (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀)
    {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume)
    (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h)
    (hsup : ∀ᵐ x, |h x| ≤ √G * lam)
    {c : ℝ} (hc : 0 < c)
    (hvol : volume {x | c ≤ -gravPotential G ρ x} < (∞ : ℝ≥0∞))
    (hlocal : IntegrableOn (gravField G ρ) {x | c ≤ -gravPotential G ρ x}) :
    IntegrableOn
        (fun x => h x * ⟪Bext x + b x, gravField G ρ x⟫)
        {x | c ≤ -gravPotential G ρ x} ∧
      (∫ x in {x | c ≤ -gravPotential G ρ x}, ‖gravField G ρ x‖ ^ 2) =
        -(∫ x in {x | c ≤ -gravPotential G ρ x},
          h x * ⟪Bext x + b x, gravField G ρ x⟫) := by
  classical
  let S : Set E3 := {x | c ≤ -gravPotential G ρ x}
  have hu : AEStronglyMeasurable (fun x => -gravPotential G ρ x) volume :=
    (grav_integrable G hρ.integrable).2.2.1.aestronglyMeasurable.neg
  have hS : NullMeasurableSet S volume :=
    aestronglyMeasurable_const.nullMeasurableSet_le hu
  have hg : MemLp (gravField G ρ) 2 volume :=
    gravField_memLp G hρ.integrable hρ.memLp
  have hgi : Integrable (fun x => ‖gravField G ρ x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hbi : Integrable (fun x => ‖b x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  obtain ⟨hprod, _⟩ :=
    outer_integral_cauchy_schwarz
      (μ := volume.restrict S)
      hb.aestronglyMeasurable.norm.restrict
      hg.aestronglyMeasurable.norm.restrict
      hbi.integrableOn hgi.integrableOn
  have hbound :
      Integrable
        (fun x => √G * lam *
          (B₀ * ‖gravField G ρ x‖ + ‖b x‖ * ‖gravField G ρ x‖))
        (volume.restrict S) :=
    ((hlocal.norm.const_mul B₀).add hprod).const_mul (√G * lam)
  have hloadMeas :
      AEStronglyMeasurable
        (fun x => h x * ⟪Bext x + b x, gravField G ρ x⟫)
        (volume.restrict S) :=
    (hh.bounded.aestronglyMeasurable.mul
      ((hmeas.add hb.aestronglyMeasurable).inner hg.aestronglyMeasurable)).restrict
  have hi :
      IntegrableOn
        (fun x => h x * ⟪Bext x + b x, gravField G ρ x⟫) S := by
    apply hbound.mono' hloadMeas
    filter_upwards [ae_restrict_of_ae hext, ae_restrict_of_ae hsup] with x hx hy
    change ‖h x * ⟪Bext x + b x, gravField G ρ x⟫‖ ≤
      √G * lam *
        (B₀ * ‖gravField G ρ x‖ + ‖b x‖ * ‖gravField G ρ x‖)
    rw [Real.norm_eq_abs, abs_mul]
    have hinner :
        |⟪Bext x + b x, gravField G ρ x⟫| ≤
          (B₀ + ‖b x‖) * ‖gravField G ρ x‖ := by
      calc
        |⟪Bext x + b x, gravField G ρ x⟫| ≤
            ‖Bext x + b x‖ * ‖gravField G ρ x‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (B₀ + ‖b x‖) * ‖gravField G ρ x‖ :=
          mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add hx le_rfl)) (norm_nonneg _)
    calc
      |h x| * |⟪Bext x + b x, gravField G ρ x⟫| ≤
          (√G * lam) * ((B₀ + ‖b x‖) * ‖gravField G ρ x‖) :=
        mul_le_mul hy hinner (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg G) hlam)
      _ = √G * lam *
          (B₀ * ‖gravField G ρ x‖ + ‖b x‖ * ‖gravField G ρ x‖) := by
        ring
  have hφ :
      AEStronglyMeasurable
        (fun x => max (-gravPotential G ρ x - c) 0) volume :=
    ((hu.aemeasurable.sub aemeasurable_const).max aemeasurable_const).aestronglyMeasurable
  have hcut :
      AEStronglyMeasurable (S.indicator (gravField G ρ)) volume :=
    hg.aestronglyMeasurable.indicator₀ hS
  have hv :
      HasDirichletGrad (fun x => max (-gravPotential G ρ x - c) 0)
        (S.indicator (gravField G ρ)) :=
    (grav_dirichlet G hρ.integrable hρ.memLp).above hu hg.aestronglyMeasurable hc
  obtain ⟨hρφ, hp⟩ :=
    grav_pairing G hρ.integrable hρ.memLp hv hφ hcut
  have hweak :=
    outer_high_cut_weak_testing hG hlam hB₀ hmeas hext hb hρ hh hsup
      hc hvol hlocal hρφ hi
  have hpoint (x : E3) :
      S.indicator (fun y => ‖gravField G ρ y‖ ^ 2) x =
        ⟪gravField G ρ x, S.indicator (gravField G ρ) x⟫ := by
    by_cases hx : x ∈ S <;> simp [hx, real_inner_self_eq_norm_sq]
  refine ⟨hi, ?_⟩
  calc
    (∫ x in S, ‖gravField G ρ x‖ ^ 2) =
        ∫ x, S.indicator (fun y => ‖gravField G ρ y‖ ^ 2) x :=
      (integral_indicator₀ hS).symm
    _ = ∫ x, ⟪gravField G ρ x, S.indicator (gravField G ρ) x⟫ :=
      integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = 4 * Real.pi * G * ∫ x, ρ x * max (-gravPotential G ρ x - c) 0 := hp
    _ = -(∫ x in S, h x * ⟪Bext x + b x, gravField G ρ x⟫) := by
      rw [hweak, neg_neg]

private theorem outer_high_cut_loading_bound
    {G lam B₀ : ℝ}
    (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀)
    {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume)
    (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h)
    (hsup : ∀ᵐ x, |h x| ≤ √G * lam)
    {c : ℝ} (hc : 0 < c)
    (hvol : volume {x | c ≤ -gravPotential G ρ x} < (∞ : ℝ≥0∞))
    (hlocal : IntegrableOn (gravField G ρ) {x | c ≤ -gravPotential G ρ x}) :
    (∫ x in {x | c ≤ -gravPotential G ρ x}, ‖gravField G ρ x‖ ^ 2) ≤
      √G * lam *
        (√(∫ x, ‖b x‖ ^ 2) *
            √(∫ x in {x | c ≤ -gravPotential G ρ x}, ‖gravField G ρ x‖ ^ 2) +
          B₀ * (∫ x in {x | c ≤ -gravPotential G ρ x}, ‖gravField G ρ x‖)) := by
  let S : Set E3 := {x | c ≤ -gravPotential G ρ x}
  have hu : AEStronglyMeasurable (fun x => -gravPotential G ρ x) volume :=
    (grav_integrable G hρ.integrable).2.2.1.aestronglyMeasurable.neg
  have hS : NullMeasurableSet S volume :=
    aestronglyMeasurable_const.nullMeasurableSet_le hu
  have hg : MemLp (gravField G ρ) 2 volume :=
    gravField_memLp G hρ.integrable hρ.memLp
  have hgi : Integrable (fun x => ‖gravField G ρ x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hbi : Integrable (fun x => ‖b x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).mp hb
  obtain ⟨hi, hpair⟩ :=
    outer_high_cut_loading_pairing hG hlam hB₀ hmeas hext hb hρ hh hsup
      hc hvol hlocal
  obtain ⟨hprod, hcs⟩ :=
    outer_integral_cauchy_schwarz
      (μ := volume.restrict S)
      hb.aestronglyMeasurable.norm.restrict
      hg.aestronglyMeasurable.norm.restrict
      hbi.integrableOn hgi.integrableOn
  have hbound :
      Integrable
        (fun x => √G * lam *
          (B₀ * ‖gravField G ρ x‖ + ‖b x‖ * ‖gravField G ρ x‖))
        (volume.restrict S) :=
    ((hlocal.norm.const_mul B₀).add hprod).const_mul (√G * lam)
  have hpoint :
      ∀ᵐ x ∂(volume.restrict S),
        -(h x * ⟪Bext x + b x, gravField G ρ x⟫) ≤
          √G * lam *
            (B₀ * ‖gravField G ρ x‖ + ‖b x‖ * ‖gravField G ρ x‖) := by
    filter_upwards [ae_restrict_of_ae hext, ae_restrict_of_ae hsup] with x hx hy
    have hinner :
        |⟪Bext x + b x, gravField G ρ x⟫| ≤
          (B₀ + ‖b x‖) * ‖gravField G ρ x‖ := by
      calc
        |⟪Bext x + b x, gravField G ρ x⟫| ≤
            ‖Bext x + b x‖ * ‖gravField G ρ x‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (B₀ + ‖b x‖) * ‖gravField G ρ x‖ :=
          mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add hx le_rfl)) (norm_nonneg _)
    calc
      -(h x * ⟪Bext x + b x, gravField G ρ x⟫) ≤
          |h x * ⟪Bext x + b x, gravField G ρ x⟫| :=
        neg_le_abs _
      _ = |h x| * |⟪Bext x + b x, gravField G ρ x⟫| := abs_mul _ _
      _ ≤ (√G * lam) * ((B₀ + ‖b x‖) * ‖gravField G ρ x‖) :=
        mul_le_mul hy hinner (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg G) hlam)
      _ = √G * lam *
          (B₀ * ‖gravField G ρ x‖ + ‖b x‖ * ‖gravField G ρ x‖) := by
        ring
  have hmain :
      (∫ x in S, ‖gravField G ρ x‖ ^ 2) ≤
        √G * lam *
          (B₀ * (∫ x in S, ‖gravField G ρ x‖) +
            ∫ x in S, ‖b x‖ * ‖gravField G ρ x‖) := by
    calc
      (∫ x in S, ‖gravField G ρ x‖ ^ 2) =
          -(∫ x in S, h x * ⟪Bext x + b x, gravField G ρ x⟫) := hpair
      _ = ∫ x in S, -(h x * ⟪Bext x + b x, gravField G ρ x⟫) := by
        rw [integral_neg]
      _ ≤ ∫ x in S, √G * lam *
          (B₀ * ‖gravField G ρ x‖ + ‖b x‖ * ‖gravField G ρ x‖) :=
        integral_mono_ae hi.neg hbound hpoint
      _ = √G * lam *
          (B₀ * (∫ x in S, ‖gravField G ρ x‖) +
            ∫ x in S, ‖b x‖ * ‖gravField G ρ x‖) := by
        rw [integral_const_mul,
          integral_add (hlocal.norm.const_mul B₀) hprod,
          integral_const_mul]
  have hbb : (∫ x in S, ‖b x‖ ^ 2) ≤ ∫ x, ‖b x‖ ^ 2 := by
    have hsplit := integral_add_compl₀ hS hbi
    have hcomp : 0 ≤ ∫ x in Sᶜ, ‖b x‖ ^ 2 :=
      integral_nonneg fun x => sq_nonneg ‖b x‖
    linarith only [hsplit, hcomp]
  have hcs' :
      (∫ x in S, ‖b x‖ * ‖gravField G ρ x‖) ≤
        √(∫ x, ‖b x‖ ^ 2) *
          √(∫ x in S, ‖gravField G ρ x‖ ^ 2) :=
    hcs.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hbb) (Real.sqrt_nonneg _))
  calc
    (∫ x in S, ‖gravField G ρ x‖ ^ 2) ≤
        √G * lam *
          (B₀ * (∫ x in S, ‖gravField G ρ x‖) +
            ∫ x in S, ‖b x‖ * ‖gravField G ρ x‖) := hmain
    _ ≤ √G * lam *
        (B₀ * (∫ x in S, ‖gravField G ρ x‖) +
          √(∫ x, ‖b x‖ ^ 2) *
            √(∫ x in S, ‖gravField G ρ x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hcs')
        (mul_nonneg (Real.sqrt_nonneg G) hlam)
    _ = √G * lam *
        (√(∫ x, ‖b x‖ ^ 2) *
            √(∫ x in S, ‖gravField G ρ x‖ ^ 2) +
          B₀ * (∫ x in S, ‖gravField G ρ x‖)) := by
      ring

private theorem outer_truncation_estimate
    {G lam B₀ : ℝ}
    (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀)
    {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume)
    (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h)
    (hsup : ∀ᵐ x, |h x| ≤ √G * lam)
    {R : ℝ} (hR : 0 < R) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      (∫ x, ‖gravField G ρ x‖ ^ 2) ≤
        Y ^ 2 + 4 * Real.pi * G ^ 2 * (∫ x, ρ x) ^ 2 / R ∧
      Y ^ 2 ≤ (√G * lam * √(∫ x, ‖b x‖ ^ 2)) * Y +
        4 * Real.pi * G * √G * lam * B₀ * (∫ x, ρ x) * R := by
  classical
  by_cases hM : 0 < ∫ x, ρ x
  · let c : ℝ := G * (∫ x, ρ x) / R
    let S : Set E3 := {x | c ≤ -gravPotential G ρ x}
    have hc : 0 < c := div_pos (mul_pos hG hM) hR
    have hu : AEStronglyMeasurable (fun x => -gravPotential G ρ x) volume :=
      (grav_integrable G hρ.integrable).2.2.1.aestronglyMeasurable.neg
    have hg : MemLp (gravField G ρ) 2 volume :=
      gravField_memLp G hρ.integrable hρ.memLp
    have hgi : Integrable (fun x => ‖gravField G ρ x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    have hS : NullMeasurableSet S volume := by
      change NullMeasurableSet {x | c ≤ -gravPotential G ρ x} volume
      exact aestronglyMeasurable_const.nullMeasurableSet_le hu
    have hSc :
        NullMeasurableSet {x | -gravPotential G ρ x < c} volume :=
      hu.nullMeasurableSet_lt aestronglyMeasurable_const
    have hvol : volume S ≤ volume (Metric.ball (0 : E3) R) :=
      levelSet_volume hG hρ hM hR
    have hfinite : volume S < (∞ : ℝ≥0∞) := by
      calc
        volume S ≤ volume (Metric.ball (0 : E3) R) := hvol
        _ ≤ volume (Metric.closedBall (0 : E3) R) :=
          measure_mono Metric.ball_subset_closedBall
        _ < (∞ : ℝ≥0∞) := (isCompact_closedBall (0 : E3) R).measure_lt_top
    obtain ⟨hlocal, hL1⟩ :=
      setIntegral_gravField_le hG hρ.nonneg hρ.integrable hS hR hvol
    have hhigh :=
      outer_high_cut_loading_bound hG hlam hB₀ hmeas hext hb hρ hh hsup
        hc hfinite hlocal
    have hlow := outer_low_cut_bound₀ hG hρ hu hc hSc
    have hcoef :
        4 * Real.pi * G * (∫ x, ρ x) * c =
          4 * Real.pi * G ^ 2 * (∫ x, ρ x) ^ 2 / R := by
      dsimp [c]
      ring
    rw [hcoef] at hlow
    let A : ℝ := ∫ x in S, ‖gravField G ρ x‖ ^ 2
    have hA : 0 ≤ A :=
      integral_nonneg (fun x => sq_nonneg ‖gravField G ρ x‖)
    have hAsq : (√A) ^ 2 = A := Real.sq_sqrt hA
    have hcompl : Sᶜ = {x | -gravPotential G ρ x < c} := by
      ext x
      simp only [S, mem_compl_iff, mem_setOf_eq, not_le]
    have hsplit :
        (∫ x, ‖gravField G ρ x‖ ^ 2) =
          A + (∫ x in {x | -gravPotential G ρ x < c}, ‖gravField G ρ x‖ ^ 2) := by
      have hi := integral_add_compl₀ hS hgi
      rw [hcompl] at hi
      exact hi.symm
    refine ⟨√A, Real.sqrt_nonneg A, ?_, ?_⟩
    · rw [hAsq, hsplit]
      exact add_le_add le_rfl hlow
    · rw [hAsq]
      calc
        A ≤ √G * lam *
            (√(∫ x, ‖b x‖ ^ 2) * √A +
              B₀ * (∫ x in S, ‖gravField G ρ x‖)) := hhigh
        _ ≤ √G * lam *
            (√(∫ x, ‖b x‖ ^ 2) * √A +
              B₀ * (4 * Real.pi * G * (∫ x, ρ x) * R)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg G) hlam)
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL1 hB₀)
        _ = (√G * lam * √(∫ x, ‖b x‖ ^ 2)) * √A +
            4 * Real.pi * G * √G * lam * B₀ * (∫ x, ρ x) * R := by
          ring
  · have hMz : (∫ x, ρ x) = 0 :=
      le_antisymm (le_of_not_gt hM) (integral_nonneg hρ.nonneg)
    have hgzero : gravField G ρ = 0 :=
      outer_field_zero_of_mass_zero hρ hMz
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp [hgzero, hMz]
    · simp [hMz]

private theorem outer_radius_bound
    {G lam B₀ : ℝ}
    (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀)
    {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume)
    (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h)
    (hsup : ∀ᵐ x, |h x| ≤ √G * lam)
    {R : ℝ} (hR : 0 < R) :
    |gravEnergy G ρ| ≤
      lam ^ 2 * magEnergy b +
        (lam * √G * B₀ * (∫ x, ρ x)) * R +
        (G * (∫ x, ρ x) ^ 2 / 2) / R := by
  obtain ⟨Y, _, htot, hY⟩ :=
    outer_truncation_estimate hG hlam hB₀ hmeas hext hb hρ hh hsup hR
  have hI : 0 ≤ ∫ x, ‖b x‖ ^ 2 :=
    integral_nonneg (fun x => sq_nonneg ‖b x‖)
  have hs := square_le_of_linear hY
  have hcoef :
      (√G * lam * √(∫ x, ‖b x‖ ^ 2)) ^ 2 =
        G * lam ^ 2 * (∫ x, ‖b x‖ ^ 2) := by
    simp only [mul_pow, Real.sq_sqrt hG.le, Real.sq_sqrt hI]
  rw [hcoef] at hs
  have htotal :
      (∫ x, ‖gravField G ρ x‖ ^ 2) ≤
        G * lam ^ 2 * (∫ x, ‖b x‖ ^ 2) +
          8 * Real.pi * G * √G * lam * B₀ * (∫ x, ρ x) * R +
          4 * Real.pi * G ^ 2 * (∫ x, ρ x) ^ 2 / R := by
    nlinarith only [htot, hs]
  rw [abs_gravEnergy hG]
  calc
    1 / (8 * Real.pi * G) * (∫ x, ‖gravField G ρ x‖ ^ 2) ≤
        1 / (8 * Real.pi * G) *
          (G * lam ^ 2 * (∫ x, ‖b x‖ ^ 2) +
            8 * Real.pi * G * √G * lam * B₀ * (∫ x, ρ x) * R +
            4 * Real.pi * G ^ 2 * (∫ x, ρ x) ^ 2 / R) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = lam ^ 2 * magEnergy b +
        (lam * √G * B₀ * (∫ x, ρ x)) * R +
        (G * (∫ x, ρ x) ^ 2 / 2) / R := by
      unfold magEnergy
      field_simp [ne_of_gt hG, ne_of_gt Real.pi_pos, ne_of_gt hR] <;> ring

theorem prove_theorem_outer {G lam B₀ : ℝ} (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀) {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h) (hsup : ∀ᵐ x, |h x| ≤ √G * lam) :
    |gravEnergy G ρ| ≤ lam ^ 2 * magEnergy b + outerConst G lam B₀ (∫ x, ρ x) := by
  have hM : 0 ≤ ∫ x, ρ x := integral_nonneg hρ.nonneg
  refine le_add_of_radius_bounds
    (a := lam * √G * B₀ * (∫ x, ρ x))
    (d := G * (∫ x, ρ x) ^ 2 / 2)
    ?_ ?_ ?_ ?_ ?_
  · positivity
  · positivity
  · unfold outerConst
    positivity
  · exact outerConst_square hG hlam hB₀ hM
  · intro R hR
    exact outer_radius_bound hG hlam hB₀ hmeas hext hb hρ hh hsup hR

end MagneticThreshold

end
