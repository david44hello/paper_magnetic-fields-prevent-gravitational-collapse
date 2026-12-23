/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DirichletBasic

/-! # Cutting a function at a level -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma aestronglyMeasurable_indicator_lt {v : E3 → ℝ} {V : E3 → E3}
    (h₁ : AEStronglyMeasurable v volume) (h₂ : AEStronglyMeasurable V volume) (c : ℝ) :
    AEStronglyMeasurable ({x | v x < c}.indicator V) volume := by
  have hs : MeasurableSet {x | h₁.mk v x < c} :=
    measurableSet_lt h₁.stronglyMeasurable_mk.measurable measurable_const
  refine (h₂.indicator hs).congr ?_
  filter_upwards [h₁.ae_eq_mk] with x hx
  simp only [Set.indicator_apply, Set.mem_setOf_eq, hx]

private lemma gradient_comp {T : ℝ → ℝ} {φ : E3 → ℝ} (hT : Differentiable ℝ T)
    (hφ : Differentiable ℝ φ) (x : E3) :
    gradient (fun y => T (φ y)) x = deriv T (φ x) • gradient φ x := by
  have h1 : HasDerivAt T (deriv T (φ x)) (φ x) := (hT (φ x)).hasDerivAt
  have h2 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ x).hasFDerivAt
  have hcomp : fderiv ℝ (fun y => T (φ y)) x = deriv T (φ x) • fderiv ℝ φ x := by
    have hcf := (h1.hasFDerivAt.comp x h2).fderiv
    change fderiv ℝ (fun y => T (φ y)) x = _ at hcf
    rw [hcf]
    ext v
    simp [smul_eq_mul, mul_comm]
  simp only [gradient, hcomp, map_smul]

private lemma eLpNorm_mono_of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E3 → E} {g : E3 → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : eLpNorm f p volume ≤ eLpNorm g p volume := by
  have h1 : eLpNorm f p volume = eLpNorm' f p.toReal volume := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp]
    exact hf
  have h2 : eLpNorm g p volume = eLpNorm' g p.toReal volume := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp]
    exact hg
  rw [h1, h2, eLpNorm', eLpNorm']
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hq.le) (by
    try rw [one_div]
    exact inv_nonneg.mpr hq.le)
  have hofE : ‖f x‖ₑ = ENNReal.ofReal ‖f x‖ := by
    rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]; rfl
  have hofF : ‖g x‖ₑ = ENNReal.ofReal ‖g x‖ := by
    rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]; rfl
  rw [hofE, hofF]
  exact ENNReal.ofReal_le_ofReal (h x)

private lemma tendsto_eLpNorm_zero_of_dominated {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E3 → E} {bound : E3 → ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤)
    (hFm : ∀ n, AEStronglyMeasurable (F n) volume)
    (hb : MemLp bound p volume)
    (hbound : ∀ n, ∀ᵐ x, ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) p volume) atTop (𝓝 0) := by
  set q : ℝ := p.toReal
  have hq : 0 < q := ENNReal.toReal_pos hp0 hp
  have hcont : Continuous (fun y : E => ‖y‖ ^ q) :=
    continuous_norm.rpow_const fun _ => Or.inr hq.le
  have hg_meas : ∀ n, AEStronglyMeasurable (fun x => ‖F n x‖ ^ q) volume :=
    fun n => hcont.comp_aestronglyMeasurable (hFm n)
  have hb_int : Integrable (fun x => ‖bound x‖ ^ q) volume :=
    hb.integrable_norm_rpow hp0 hp
  have hg_bound : ∀ n, ∀ᵐ x, ‖‖F n x‖ ^ q‖ ≤ ‖bound x‖ ^ q := fun n => by
    filter_upwards [hbound n] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
    exact Real.rpow_le_rpow (norm_nonneg _) (hx.trans (le_abs_self _)) hq.le
  have hg_lim : ∀ᵐ x, Tendsto (fun n => ‖F n x‖ ^ q) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    have h0 : Tendsto (fun n => ‖F n x‖ ^ q) atTop (𝓝 (‖(0 : E)‖ ^ q)) :=
      ((hcont.tendsto 0).comp hx).congr fun _ => by simp only [Function.comp_apply]
    rwa [norm_zero, Real.zero_rpow hq.ne'] at h0
  have hint : Tendsto (fun n => ∫ x, ‖F n x‖ ^ q) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖bound x‖ ^ q)
      hg_meas hb_int hg_bound hg_lim
  have hof : ∀ y : E, ENNReal.ofReal ‖y‖ = ‖y‖ₑ := fun y => by
    rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]; rfl
  have heq : ∀ n, eLpNorm (F n) p volume = (ENNReal.ofReal (∫ x, ‖F n x‖ ^ q)) ^ (1 / q) := fun n => by
    have hg_int : Integrable (fun x => ‖F n x‖ ^ q) volume :=
      hb_int.mono' (hg_meas n) (hg_bound n)
    have hlin : ENNReal.ofReal (∫ x, ‖F n x‖ ^ q) = ∫⁻ x, ‖F n x‖ₑ ^ q := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, hof]
    rw [eLpNorm_eq_eLpNorm' hp0 hp, eLpNorm']
    simp only [one_div]
    change (∫⁻ x, ‖F n x‖ₑ ^ q) ^ q⁻¹ = _
    rw [← hlin]
    exact hFm n
  simp_rw [heq]
  have h1 : Tendsto (fun n => ENNReal.ofReal (∫ x, ‖F n x‖ ^ q)) atTop (𝓝 0) := by
    have h1' : Tendsto (fun n => ENNReal.ofReal (∫ x, ‖F n x‖ ^ q)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ((ENNReal.continuous_ofReal.tendsto 0).comp hint).congr fun _ => by
        simp only [Function.comp_apply]
    rwa [ENNReal.ofReal_zero] at h1'
  have h2 : Tendsto (fun n => ENNReal.ofReal (∫ x, ‖F n x‖ ^ q) ^ (1 / q)) atTop
      (𝓝 ((0 : ℝ≥0∞) ^ (1 / q))) :=
    (((ENNReal.continuous_rpow_const : Continuous fun x : ℝ≥0∞ => x ^ (1 / q)).tendsto 0).comp h1).congr
      fun _ => by simp only [Function.comp_apply]
  rwa [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq)] at h2

private lemma hasDirichletGrad_of_tendsto {w : ℕ → E3 → ℝ} {W : ℕ → E3 → E3} {v : E3 → ℝ} {V : E3 → E3}
    (hw : ∀ k, HasDirichletGrad (w k) (W k))
    (hlim₁ : Tendsto (fun k => eLpNorm (fun x => w k x - v x) 6 volume) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun k => eLpNorm (fun x => W k x - V x) 2 volume) atTop (𝓝 0)) :
    HasDirichletGrad v V := by
  have hex : ∀ k : ℕ, ∃ ψ : E3 → ℝ, IsTest ψ ∧
      eLpNorm (fun x => ψ x - w k x) 6 volume ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      eLpNorm (fun x => gradient ψ x - W k x) 2 volume ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨φ, hφ_test, hφ₁, hφ₂⟩ := hw k
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hev₁ := hφ₁.eventually (Iio_mem_nhds hε)
    have hev₂ := hφ₂.eventually (Iio_mem_nhds hε)
    obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
    exact ⟨φ n, hφ_test n, le_of_lt hn₁, le_of_lt hn₂⟩
  choose ψ hψ_test hψ₁ hψ₂ using hex
  have hε_lim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have hadd : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil b, fun n hn => by
        have : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)
        linarith⟩
    have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp hadd).congr fun _ => by simp only [Function.comp_apply]
      simpa [one_div] using h0
    have hε' : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ((ENNReal.continuous_ofReal.tendsto 0).comp hinv).congr fun _ => by
        simp only [Function.comp_apply]
    rwa [ENNReal.ofReal_zero] at hε'
  refine ⟨ψ, hψ_test, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hε_lim.add hlim₁) (fun _ => zero_le) (fun k => ?_)
    have heq : (fun x => ψ k x - v x) = (fun x => ψ k x - w k x) + (fun x => w k x - v x) := by
      funext x; simp only [Pi.add_apply]; abel
    rw [heq]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hψ₁ k) le_rfl)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hε_lim.add hlim₂) (fun _ => zero_le) (fun k => ?_)
    have heq : (fun x => gradient (ψ k) x - V x) =
        (fun x => gradient (ψ k) x - W k x) + (fun x => W k x - V x) := by
      funext x; simp only [Pi.add_apply]; abel
    rw [heq]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hψ₂ k) le_rfl)

private lemma exists_smooth_cuts {c : ℝ} (hc : 0 < c) :
    ∃ T : ℕ → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (T k)) ∧
      (∀ k, T k 0 = 0) ∧
      (∀ k t, 0 ≤ deriv (T k) t ∧ deriv (T k) t ≤ 1) ∧
      (∀ k t, |T k t| ≤ |t|) ∧
      (∀ t, Tendsto (fun k => T k t) atTop (𝓝 (min t c))) ∧
      (∀ t, Tendsto (fun k => deriv (T k) t) atTop (𝓝 (if t < c then (1 : ℝ) else 0))) := by
  let s : ℕ → ℝ → ℝ := fun k x => Real.smoothTransition (((k : ℝ) + 2) * (c - x) / c)
  let T : ℕ → ℝ → ℝ := fun k t => ∫ x in (0 : ℝ)..t, s k x
  let a : ℕ → ℝ := fun k => c - c / ((k : ℝ) + 2)
  have hs_smooth : ∀ k, ContDiff ℝ ∞ (s k) := fun k =>
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const c)
  have hs_cont : ∀ k, Continuous (s k) := fun k => (hs_smooth k).continuous
  have hT_hasDeriv : ∀ k t, HasDerivAt (T k) (s k t) t := fun k t =>
    intervalIntegral.integral_hasDerivAt_right ((hs_cont k).intervalIntegrable 0 t)
      ((hs_cont k).stronglyMeasurableAtFilter _ _) (hs_cont k).continuousAt
  have hT_deriv_eq : ∀ k t, deriv (T k) t = s k t := fun k t => (hT_hasDeriv k t).deriv
  have ha_pos : ∀ k, 0 < a k := fun k => by
    change 0 < c - c / ((k : ℝ) + 2)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hgt : (1 : ℝ) < (k : ℝ) + 2 := by linarith
    linarith [div_lt_self hc hgt]
  have ha_lt : ∀ k, a k < c := fun k => by
    change c - c / ((k : ℝ) + 2) < c
    have hpos : 0 < c / ((k : ℝ) + 2) := div_pos hc (by positivity)
    linarith
  have ha_tendsto : Tendsto a atTop (𝓝 c) := by
    have hadd : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil b, fun n hn => by
        have : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)
        linarith⟩
    have hdiv : Tendsto (fun k : ℕ => c / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c)).mul (tendsto_inv_atTop_zero.comp hadd)
    simpa [a] using (tendsto_const_nhds (x := c)).sub hdiv
  have hs_one : ∀ k {x}, x ≤ a k → s k x = 1 := fun k {x} hx => by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hc]
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hmul : c / ((k : ℝ) + 2) ≤ c - x := by
      change x ≤ c - c / ((k : ℝ) + 2) at hx
      linarith
    calc c = ((k : ℝ) + 2) * (c / ((k : ℝ) + 2)) := by field_simp [hpos.ne']
      _ ≤ ((k : ℝ) + 2) * (c - x) := mul_le_mul_of_nonneg_left hmul hpos.le
  have hs_zero : ∀ k {x}, c ≤ x → s k x = 0 := fun k {x} hx => by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hc.le
  have hT_eq_of_le : ∀ k {t}, t ≤ a k → T k t = t := fun k {t} ht => by
    have hcongr : ∫ x in (0 : ℝ)..t, s k x = ∫ x in (0 : ℝ)..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => hs_one k ?_
      exact hx.2.trans (max_le (ha_pos k).le ht)
    simpa [T] using hcongr
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hdiff : Differentiable ℝ (T k) := fun t => (hT_hasDeriv k t).differentiableAt
    have hdeq : deriv (T k) = s k := funext (hT_deriv_eq k)
    exact contDiff_infty_iff_deriv.mpr ⟨hdiff, hdeq ▸ hs_smooth k⟩
  · intro k
    exact intervalIntegral.integral_same
  · intro k t
    rw [hT_deriv_eq k t]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro k t
    have hdiff : Differentiable ℝ (T k) := fun x => (hT_hasDeriv k x).differentiableAt
    have hnn : ∀ x, ‖deriv (T k) x‖₊ ≤ (1 : ℝ≥0) := fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, hT_deriv_eq k x,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hL := (lipschitzWith_of_nnnorm_deriv_le hdiff hnn).dist_le_mul t 0
    have h0 : T k 0 = 0 := intervalIntegral.integral_same
    simpa [Real.dist_eq, h0] using hL
  · intro t
    by_cases ht : t < c
    · rw [min_eq_left ht.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_tendsto.eventually (Ioi_mem_nhds ht)] with k hk
      exact (hT_eq_of_le k hk.le).symm
    · have hct : c ≤ t := not_lt.mp ht
      rw [min_eq_right hct]
      have hbounds : ∀ k, a k ≤ T k t ∧ T k t ≤ c := fun k => by
        have h1 : (∫ x in (0 : ℝ)..a k, s k x) + (∫ x in a k..c, s k x) = ∫ x in (0 : ℝ)..c, s k x :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hs_cont k).intervalIntegrable _ _) ((hs_cont k).intervalIntegrable _ _)
        have h2 : (∫ x in (0 : ℝ)..c, s k x) + (∫ x in c..t, s k x) = ∫ x in (0 : ℝ)..t, s k x :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hs_cont k).intervalIntegrable _ _) ((hs_cont k).intervalIntegrable _ _)
        have hpart1 : ∫ x in (0 : ℝ)..a k, s k x = a k := hT_eq_of_le k le_rfl
        have hpart3 : ∫ x in c..t, s k x = 0 := by
          have hcongr : ∫ x in c..t, s k x = ∫ x in c..t, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun x hx => hs_zero k ?_
            exact (le_min le_rfl hct).trans hx.1
          simpa using hcongr
        have hmid_lo : 0 ≤ ∫ x in a k..c, s k x :=
          intervalIntegral.integral_nonneg (ha_lt k).le fun _ _ => Real.smoothTransition.nonneg _
        have hmid_hi : ∫ x in a k..c, s k x ≤ c - a k := by
          have hmono : ∫ x in a k..c, s k x ≤ ∫ _ in a k..c, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (ha_lt k).le
              ((hs_cont k).intervalIntegrable _ _) intervalIntegrable_const
              fun _ _ => Real.smoothTransition.le_one _
          simpa using hmono
        change a k ≤ ∫ x in (0 : ℝ)..t, s k x ∧ ∫ x in (0 : ℝ)..t, s k x ≤ c
        constructor <;> linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha_tendsto tendsto_const_nhds
        (fun k => (hbounds k).1) (fun k => (hbounds k).2)
  · intro t
    by_cases ht : t < c
    · simp only [ht, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ha_tendsto.eventually (Ioi_mem_nhds ht)] with k hk
      rw [hT_deriv_eq k t]
      exact (hs_one k hk.le).symm
    · simp only [ht, ↓reduceIte]
      refine tendsto_const_nhds.congr fun k => ?_
      rw [hT_deriv_eq k t]
      exact (hs_zero k (not_lt.mp ht)).symm

private lemma HasDirichletGrad.comp_smooth {v : E3 → ℝ} {V : E3 → E3}
    (hv : HasDirichletGrad v V) (h₁ : AEStronglyMeasurable v volume)
    (h₂ : AEStronglyMeasurable V volume) {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T)
    (hT0 : T 0 = 0) (hTd : ∀ t, 0 ≤ deriv T t ∧ deriv T t ≤ 1) :
    HasDirichletGrad (fun x => T (v x)) (fun x => deriv T (v x) • V x) := by
  have hV_lp : MemLp V 2 volume := (hv.memLp h₁ h₂).2
  have hT1 : ContDiff ℝ 1 T := hT.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hT_diff : Differentiable ℝ T := (contDiff_one_iff_deriv.mp hT1).1
  have hTd_cont : Continuous (deriv T) := (contDiff_one_iff_deriv.mp hT1).2
  have hT_lip : ∀ a b : ℝ, ‖T a - T b‖ ≤ ‖a - b‖ := by
    have hnn : ∀ t, ‖deriv T t‖₊ ≤ (1 : ℝ≥0) := fun t => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hTd t).1], (hTd t).2⟩
    have hL : LipschitzWith 1 T := lipschitzWith_of_nnnorm_deriv_le hT_diff hnn
    intro a b
    simpa [dist_eq_norm] using hL.dist_le_mul a b
  obtain ⟨φ, hφ_test, hφ_v, hφ_V⟩ := hv
  have hφ_diff : ∀ n, Differentiable ℝ (φ n) := fun n =>
    (contDiff_one_iff_fderiv.mp
      ((hφ_test n).1.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))).1
  have hφ_fderiv_cont : ∀ n, Continuous (fderiv ℝ (φ n)) := fun n =>
    (contDiff_one_iff_fderiv.mp
      ((hφ_test n).1.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))).2
  have hgrad_cont : ∀ n, Continuous (gradient (φ n)) := fun n => by
    change Continuous (fun x => gradient (φ n) x)
    simp only [gradient]
    exact (LinearIsometryEquiv.continuous _).comp (hφ_fderiv_cont n)
  have htim : TendstoInMeasure volume φ atTop v :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (6 : ℝ≥0∞) ≠ 0) hφ_v
  obtain ⟨ns, hns, hae⟩ := htim.exists_seq_tendsto_ae
  refine ⟨fun i x => T (φ (ns i) x), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hT.comp (hφ_test (ns i)).1, (hφ_test (ns i)).2.comp_left hT0⟩
  · have hφ_v_sub : Tendsto (fun i => eLpNorm (fun x => φ (ns i) x - v x) 6 volume) atTop (𝓝 0) :=
      (hφ_v.comp hns.tendsto_atTop).congr fun _ => by simp only [Function.comp_apply]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hφ_v_sub (fun _ => zero_le) (fun i => ?_)
    exact eLpNorm_mono_of_norm_le (by norm_num) (by simp)
      (((hT.continuous.comp (hφ_test (ns i)).1.continuous).aestronglyMeasurable).sub
        (hT.continuous.comp_aestronglyMeasurable h₁))
      ((hφ_test (ns i)).1.continuous.aestronglyMeasurable.sub h₁)
      fun x => hT_lip (φ (ns i) x) (v x)
  · have hterm2_lim : Tendsto
        (fun i => eLpNorm (fun x => (deriv T (φ (ns i) x) - deriv T (v x)) • V x) 2 volume)
        atTop (𝓝 0) := by
      refine tendsto_eLpNorm_zero_of_dominated (by norm_num) (by simp)
        (fun i => (((hTd_cont.comp (hφ_test (ns i)).1.continuous).aestronglyMeasurable).sub
          (hTd_cont.comp_aestronglyMeasurable h₁)).smul h₂)
        hV_lp.norm (fun i => Eventually.of_forall fun x => ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        have habs : |deriv T (φ (ns i) x) - deriv T (v x)| ≤ 1 := by
          rw [abs_le]
          constructor <;>
            linarith [(hTd (φ (ns i) x)).1, (hTd (φ (ns i) x)).2, (hTd (v x)).1, (hTd (v x)).2]
        exact mul_le_of_le_one_left (norm_nonneg _) habs
      · filter_upwards [hae] with x hx
        have hd0 : Tendsto (fun i => deriv T (φ (ns i) x)) atTop (𝓝 (deriv T (v x))) :=
          ((hTd_cont.tendsto (v x)).comp hx).congr fun _ => by simp only [Function.comp_apply]
        have hd : Tendsto (fun i => deriv T (φ (ns i) x) - deriv T (v x)) atTop (𝓝 0) := by
          simpa using hd0.sub (tendsto_const_nhds (x := deriv T (v x)))
        simpa using hd.smul (tendsto_const_nhds (x := V x))
    have hV_sub : Tendsto (fun i => eLpNorm (fun x => gradient (φ (ns i)) x - V x) 2 volume) atTop (𝓝 0) :=
      (hφ_V.comp hns.tendsto_atTop).congr fun _ => by simp only [Function.comp_apply]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hV_sub.add hterm2_lim)
      (fun _ => zero_le) (fun i => ?_)
    have hsplit : (fun x => gradient (fun y => T (φ (ns i) y)) x - deriv T (v x) • V x) =
        (fun x => deriv T (φ (ns i) x) • (gradient (φ (ns i)) x - V x)) +
        (fun x => (deriv T (φ (ns i) x) - deriv T (v x)) • V x) := by
      funext x
      rw [gradient_comp hT_diff (hφ_diff (ns i)) x]
      simp only [Pi.add_apply, smul_sub, sub_smul]
      abel
    rw [hsplit]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ le_rfl)
    refine eLpNorm_mono_of_norm_le (by norm_num) (by simp)
      (((hTd_cont.comp (hφ_test (ns i)).1.continuous).aestronglyMeasurable).smul
        ((hgrad_cont (ns i)).aestronglyMeasurable.sub h₂))
      ((hgrad_cont (ns i)).aestronglyMeasurable.sub h₂) fun x => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hTd _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hTd _).2

/-- Cutting at a level `c > 0` keeps a limit of test functions one, and the gradient is cut off where the function is above the level. -/
theorem HasDirichletGrad.min_const {v : E3 → ℝ} {V : E3 → E3} (hv : HasDirichletGrad v V) (h₁ : AEStronglyMeasurable v volume)
    (h₂ : AEStronglyMeasurable V volume) {c : ℝ} (hc : 0 < c) :
    HasDirichletGrad (fun x => min (v x) c) ({x | v x < c}.indicator V) := by
  have ⟨hv_lp, hV_lp⟩ := hv.memLp h₁ h₂
  obtain ⟨T, hT_smooth, hT_zero, hT_deriv, hT_abs, hT_lim, hTd_lim⟩ := exists_smooth_cuts hc
  have hTk_grad : ∀ k, HasDirichletGrad (fun x => T k (v x)) (fun x => deriv (T k) (v x) • V x) :=
    fun k => hv.comp_smooth h₁ h₂ (hT_smooth k) (hT_zero k) (hT_deriv k)
  have hwm : ∀ k, AEStronglyMeasurable (fun x => T k (v x)) volume :=
    fun k => (hT_smooth k).continuous.comp_aestronglyMeasurable h₁
  have hWm : ∀ k, AEStronglyMeasurable (fun x => deriv (T k) (v x) • V x) volume := fun k => by
    have hcont : Continuous (deriv (T k)) :=
      (contDiff_one_iff_deriv.mp
        ((hT_smooth k).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)))).2
    exact (hcont.comp_aestronglyMeasurable h₁).smul h₂
  have hv_min : AEStronglyMeasurable (fun x => min (v x) c) volume :=
    (continuous_id.min continuous_const).comp_aestronglyMeasurable h₁
  have hV_ind : AEStronglyMeasurable ({x | v x < c}.indicator V) volume :=
    aestronglyMeasurable_indicator_lt h₁ h₂ c
  have hlim₁ : Tendsto (fun k => eLpNorm (fun x => T k (v x) - min (v x) c) 6 volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (by norm_num) (by simp)
      (fun k => (hwm k).sub hv_min) (hv_lp.norm.const_mul 2)
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · have hmin_abs : |min (v x) c| ≤ |v x| := by
        by_cases h : v x ≤ c
        · rw [min_eq_left h]
        · have h' : c ≤ v x := (not_le.mp h).le
          rw [min_eq_right h', abs_of_pos hc, abs_of_pos (hc.trans_le h')]
          exact h'
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [abs_sub (T k (v x)) (min (v x) c), hT_abs k (v x), hmin_abs]
    · exact Eventually.of_forall fun x => by
        simpa using (hT_lim (v x)).sub (tendsto_const_nhds (x := min (v x) c))
  have hlim₂ : Tendsto (fun k => eLpNorm (fun x => deriv (T k) (v x) • V x - {x | v x < c}.indicator V x) 2 volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_zero_of_dominated (by norm_num) (by simp)
      (fun k => (hWm k).sub hV_ind) hV_lp.norm
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · by_cases h : v x < c
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, ↓reduceIte]
        have hsub : deriv (T k) (v x) • V x - V x = (deriv (T k) (v x) - 1) • V x := by
          rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs]
        have habs : |deriv (T k) (v x) - 1| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [(hT_deriv k (v x)).1, (hT_deriv k (v x)).2]
        exact mul_le_of_le_one_left (norm_nonneg _) habs
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, ↓reduceIte, sub_zero, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (hT_deriv k (v x)).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hT_deriv k (v x)).2
    · exact Eventually.of_forall fun x => by
        have h1 : Tendsto (fun k => deriv (T k) (v x) • V x) atTop
            (𝓝 ((if v x < c then (1 : ℝ) else 0) • V x)) :=
          (hTd_lim (v x)).smul tendsto_const_nhds
        have hind : (if v x < c then (1 : ℝ) else 0) • V x = {x | v x < c}.indicator V x := by
          by_cases h : v x < c <;> simp [Set.indicator_apply, h]
        rw [hind] at h1
        simpa using h1.sub (tendsto_const_nhds (x := {x | v x < c}.indicator V x))
  exact hasDirichletGrad_of_tendsto hTk_grad hlim₁ hlim₂

/-- The part of a function above a level `c > 0`. -/
theorem HasDirichletGrad.above {v : E3 → ℝ} {V : E3 → E3} (hv : HasDirichletGrad v V) (h₁ : AEStronglyMeasurable v volume)
    (h₂ : AEStronglyMeasurable V volume) {c : ℝ} (hc : 0 < c) :
    HasDirichletGrad (fun x => max (v x - c) 0) ({x | c ≤ v x}.indicator V) := by
  have hsub := hv.sub (hv.min_const h₁ h₂ hc) h₁ h₂
    ((continuous_id.min continuous_const).comp_aestronglyMeasurable h₁)
    (aestronglyMeasurable_indicator_lt h₁ h₂ c)
  refine hsub.congr (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · dsimp only
    by_cases h : v x ≤ c
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · have h' : c ≤ v x := (not_le.mp h).le
      rw [min_eq_right h', max_eq_left (sub_nonneg.mpr h')]
  · by_cases h : v x < c
    · simp [Set.indicator_apply, h, not_le.mpr h]
    · simp [Set.indicator_apply, h, not_lt.mp h]

end MagneticThreshold

end
