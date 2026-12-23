/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Limits of test functions in the Dirichlet norm -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

local notation "vol" => (volume : Measure E3)
local notation "gr" => gradient
local notation "ig" => inner_gradient_left
local notation "cS" => HasCompactSupport
local notation "κ" => (4 * Real.pi)
local notation a:65 " ~- " b:66 => fun x => a x - b x
local notation "eL" f:max p:max => eLpNorm f p vol
local notation "mL" f:max p:max => MemLp f p vol
local notation "D" => fderiv ℝ
local notation "J" x:max => (1 + ‖x‖)
local notation "Fn" => (E3 → ℝ)
local notation "Rx" => ℝ≥0∞
local notation "rg" => LinearMap.range
local notation "T0" u:max => Tendsto u atTop (𝓝 0)
open ContinuousLinearMap (lsmul)
open ENNReal (HolderTriple ofReal)
variable {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H] {p q : Rx} {P Q : Fn} {x : E3}
private lemma cl {f g : E3 → G} {c : Rx} (h : eL g p ≤ c) (e : ∀ x, f x = g x) :
  eL f p ≤ c := by
 rwa [funext e]
private lemma ng (P : Fn) (x : E3) : ‖gr P x‖ = ‖D P x‖ := by
 unfold gradient
 exact LinearIsometryEquiv.norm_map _ _
private lemma ngs (P Q : Fn) (x : E3) :
  ‖gr P x - gr Q x‖ = ‖D P x - D Q x‖ := by
 have h : gr P x - gr Q x =
   (InnerProductSpace.toDual ℝ E3).symm (D P x - D Q x) := by
  rw [map_sub]
  rfl
 rw [h, LinearIsometryEquiv.norm_map]
private lemma ing (P : Fn) (x w : E3) : ⟪w, gr P x⟫ = D P x w := by
 rw [real_inner_comm]
 exact inner_gradient_left
private lemma tC1 (h : IsTest P) : ContDiff ℝ 1 P :=
 h.1.of_le (by first | exact_mod_cast le_top | simp)
private lemma tdiff (h : IsTest P) (x : E3) : DifferentiableAt ℝ P x :=
 (tC1 h).differentiable one_ne_zero x
private lemma gadd (h : IsTest P) (h' : IsTest Q) : gr (P + Q) x = gr P x + gr Q x := by
 refine ext_inner_right ℝ fun w => ?_
 rw [inner_add_left, ig, ig, ig, fderiv_add (tdiff h x) (tdiff h' x)]
 rfl
private lemma gsub (h : IsTest P) (h' : IsTest Q) : gr (P ~- Q) x = gr P x - gr Q x := by
 refine ext_inner_right ℝ fun w => ?_
 rw [inner_sub_left, ig, ig, ig,
  fderiv_fun_sub (tdiff h x) (tdiff h' x)]
 rfl
private lemma gsm (c : ℝ) (h : IsTest P) :
  gr (c • P) x = c • gr P x := by
 refine ext_inner_right ℝ fun w => ?_
 rw [real_inner_smul_left, ig, ig, fderiv_const_smul (tdiff h x) c]
 rfl
private lemma cg (hP : ContDiff ℝ 1 P) : Continuous (gr P) := by
 have h : Continuous (D P) := hP.continuous_fderiv one_ne_zero
 exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp h
private lemma sg (P : Fn) : Function.support (gr P) ⊆ tsupport P := by
 intro x hx
 refine support_fderiv_subset ℝ (Function.mem_support.mpr fun h => ?_)
 refine Function.mem_support.mp hx ?_
 rw [← norm_eq_zero, ng, h, norm_zero]
private lemma tadd (h : IsTest P) (h' : IsTest Q) : IsTest (P + Q) :=
 ⟨h.1.add h'.1, h.2.add h'.2⟩
private lemma tsub (h : IsTest P) (h' : IsTest Q) :
  IsTest (P ~- Q) :=
 ⟨h.1.sub h'.1, h.2.comp₂_left (m := fun a b : ℝ => a - b) h'.2 (sub_zero 0)⟩
private lemma tsm (c : ℝ) (h : IsTest P) : IsTest (c • P) :=
 ⟨h.1.const_smul c, h.2.comp_left (g := fun a : ℝ => c * a) (mul_zero c)⟩
private lemma t0 : IsTest (0 : Fn) :=
 ⟨contDiff_const, HasCompactSupport.zero⟩
private lemma tLp (h : IsTest P) (p : Rx) : mL P p :=
 h.1.continuous.memLp_of_hasCompactSupport h.2
private lemma tgLp (h : IsTest P) (p : Rx) : mL (gr P) p :=
 (cg (tC1 h)).memLp_of_hasCompactSupport (h.2.mono' (sg P))
private lemma tz {a b : ℕ → Rx} (hb : T0 b) (h : ∀ n, a n ≤ b n) : T0 a :=
 tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  (fun _ => by first | exact zero_le | exact bot_le) h
private lemma tri (hp : 1 ≤ p) (a b c : E3 → G) :
  eL (a ~- c) p ≤ eL (a ~- b) p + eL (b ~- c) p := by
 refine cl (eLpNorm_add_le (μ := vol) (f := a ~- b) (g := b ~- c) hp) fun x => ?_
 show a x - c x = (a x - b x) + (b x - c x)
 abel
private lemma tri2 (hp : 1 ≤ p) (a b c d : E3 → G) :
  eL (fun x => (a x - b x) - (c x - d x)) p ≤ eL (a ~- c) p + eL (b ~- d) p := by
 refine cl (eLpNorm_sub_le (μ := vol) (f := a ~- c) (g := b ~- d) hp) fun x => ?_
 show (a x - b x) - (c x - d x) = (a x - c x) - (b x - d x)
 abel
private lemma lim_Lp {u : ℕ → E3 → G} {v : E3 → G} (hu : ∀ n, mL (u n) p)
  (h : T0 (fun n => eL (u n ~- v) p)) : mL v p := by
 obtain ⟨n, hn⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
 have h1 : mL (u n ~- v) p := hn
 refine MemLp.ae_eq (ae_of_all _ fun x => ?_) ((hu n).sub h1)
 show u n x - (u n x - v x) = v x
 abel
private lemma h65 : HolderTriple (6 / 5) 6 1 where
 inv_add_inv_eq_inv := by
  have h6 : (6 : Rx) ≠ 0 := by norm_num
  have h6' : (6 : Rx) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [ENNReal.inv_div (Or.inr h6') (Or.inr h6), inv_one, ← one_div, ENNReal.div_add_div_same]
  have h : (5 + 1 : Rx) = 6 := by norm_num
  rw [h]
  exact ENNReal.div_self h6 h6'
private abbrev Bil (b : G → H → ℝ) : Prop := (Continuous fun q : G × H => b q.1 q.2) ∧
 (∀ a c, ‖b a c‖ ≤ ‖a‖ * ‖c‖) ∧ ∀ a c d, b a (c - d) = b a c - b a d
private lemma bmul : Bil fun a c : ℝ => a * c :=
 ⟨continuous_fst.mul continuous_snd, fun a c => norm_mul_le a c, fun a c d => mul_sub a c d⟩
private lemma binn : Bil fun a c : E3 => ⟪a, c⟫ :=
 ⟨continuous_inner, fun a c => norm_inner_le_norm a c, fun a c d => inner_sub_right a c d⟩
private lemma hbil {b : G → H → ℝ} (hb : Bil b) [HolderTriple p q 1]
  {f : E3 → G} {u : E3 → H} (hf : mL f p) (hu : mL u q) :
  eL (fun x => b (f x) (u x)) 1 ≤ eL f p * eL u q := by
 have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := vol) (p := p) (q := q)
  (r := 1) b 1 hb.1 hf.aestronglyMeasurable hu.aestronglyMeasurable
  (ae_of_all _ fun x => by
   rw [NNReal.coe_one, one_mul]
   exact hb.2.1 (f x) (u x))
 rwa [ENNReal.coe_one, one_mul] at h
private lemma ibil {b : G → H → ℝ} (hb : Bil b) [HolderTriple p q 1]
  {f : E3 → G} {u : E3 → H} (hf : mL f p) (hu : mL u q) :
  Integrable (fun x => b (f x) (u x)) vol :=
 memLp_one_iff_integrable.mp
  ((hbil hb hf hu).trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hu.eLpNorm_lt_top))
private lemma tbil {b : G → H → ℝ} (hb : Bil b) [HolderTriple p q 1]
  {f : E3 → G} {u : ℕ → E3 → H} {v : E3 → H} (hf : mL f p) (hu : ∀ n, mL (u n) q)
  (hv : mL v q) (h : T0 (fun n => eL (u n ~- v) q)) :
  Tendsto (fun n => ∫ x, b (f x) (u n x)) atTop (𝓝 (∫ x, b (f x) (v x))) := by
 refine tendsto_integral_of_L1' (fun x => b (f x) (v x)) (F := fun n x => b (f x) (u n x))
  (Eventually.of_forall fun n => ibil hb hf (hu n)) ?_
 have h0 := ENNReal.Tendsto.const_mul (a := eL f p) h (Or.inr hf.eLpNorm_ne_top)
 rw [mul_zero] at h0
 refine tz h0 fun n => ?_
 refine cl (hbil hb (u := u n ~- v) hf ((hu n).sub hv)) fun x => ?_
 exact (hb.2.2 (f x) (u n x) (v x)).symm
private lemma i6 {f P : Fn} (hf : mL f (6 / 5))
  (hP : mL P 6) : Integrable (fun x => f x * P x) vol := by
 haveI := h65
 exact ibil bmul hf hP
private lemma ile {f P : Fn} (hf : mL f (6 / 5))
  (hP : mL P 6) {C : ℝ≥0} {N : Rx} (hN : N ≠ ⊤) (h : eL P 6 ≤ C * N) :
  |∫ x, f x * P x| ≤ (eL f (6 / 5)).toReal * (C * N.toReal) := by
 haveI := h65
 have h0 : eL (fun x => f x * P x) 1 ≤
   eL f (6 / 5) * eL P 6 :=
  hbil bmul hf hP
 have h1 : ‖∫ x, f x * P x‖ₑ ≤ eL f (6 / 5) * (C * N) :=
  (enorm_integral_le_lintegral_enorm _).trans
   (lintegral_enorm_le_eLpNorm_one.trans (h0.trans (mul_le_mul' le_rfl h)))
 have h2 := ENNReal.toReal_mono
  (ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hN)) h1
 rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
  Real.norm_eq_abs] at h2
 exact h2
private lemma fr3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
private lemma sob : ∃ C : ℝ≥0, ∀ P : Fn, IsTest P →
  eL P 6 ≤ C * eL (gr P) 2 := by
 refine ⟨SNormLESNormFDerivOfEqConst ℝ vol ((2 : ℝ≥0) : ℝ), fun P hP => ?_⟩
 have h := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := vol) (F := ℝ)
  (tC1 hP) hP.2 (p := (2 : ℝ≥0)) (p' := (6 : ℝ≥0)) (by norm_num)
  (by rw [fr3]; norm_num) (by rw [fr3]; norm_num)
 have e6 : ((6 : ℝ≥0) : Rx) = 6 := by simp
 have e2 : ((2 : ℝ≥0) : Rx) = 2 := by simp
 rw [e6, e2] at h
 have h3 : eL (gr P) 2 = eL (D P) 2 :=
  eLpNorm_congr_norm_ae (cg (tC1 hP)).aestronglyMeasurable
   ((tC1 hP).continuous_fderiv one_ne_zero).aestronglyMeasurable
   (ae_of_all _ fun x => ng P x)
 rw [h3]
 exact h

theorem HasDirichletGrad.memLp {v : E3 → ℝ} {V : E3 → E3} (hv : HasDirichletGrad v V) (h₁ : AEStronglyMeasurable v volume)
    (h₂ : AEStronglyMeasurable V volume) : MemLp v 6 volume ∧ MemLp V 2 volume := by
 obtain ⟨P, hP, h6, h2⟩ := hv
 exact ⟨lim_Lp (fun n => tLp (hP n) 6) h6,
  lim_Lp (fun n => tgLp (hP n) 2) h2⟩

/-- The Sobolev inequality passes to the limit. -/
theorem dirichlet_sobolev : ∃ C : ℝ≥0, ∀ (v : E3 → ℝ) (V : E3 → E3), HasDirichletGrad v V → AEStronglyMeasurable v volume →
    AEStronglyMeasurable V volume → eLpNorm v 6 volume ≤ C * eLpNorm V 2 volume := by
 obtain ⟨C, hC⟩ := sob
 refine ⟨C, fun v V hv _ _ => ?_⟩
 obtain ⟨P, hP, h6, h2⟩ := hv
 have hlim : Tendsto (fun n => eL (P n ~- v) 6 +
   (C : Rx) * (eL (gr (P n) ~- V) 2 + eL V 2)) atTop (𝓝 (0 + C * (0 + eL V 2))) :=
  h6.add (ENNReal.Tendsto.const_mul (h2.add tendsto_const_nhds) (Or.inr ENNReal.coe_ne_top))
 rw [zero_add, zero_add] at hlim
 refine ge_of_tendsto' hlim fun n => ?_
 have a1 : eL v 6 ≤ eL (P n ~- v) 6 + eL (P n) 6 := by
  rw [add_comm]
  refine cl (eLpNorm_sub_le (μ := vol) (f := P n) (g := P n ~- v) (by norm_num)) fun x => ?_
  show v x = P n x - (P n x - v x)
  abel
 have a2 : eL (gr (P n)) 2 ≤ eL (gr (P n) ~- V) 2 + eL V 2 := by
  refine cl (eLpNorm_add_le (μ := vol) (f := gr (P n) ~- V) (g := V) (by norm_num)) fun x => ?_
  show gr (P n) x = (gr (P n) x - V x) + V x
  abel
 exact a1.trans (add_le_add le_rfl ((hC (P n) (hP n)).trans (mul_le_mul' le_rfl a2)))

/-- A weak divergence can be tested against limits of test functions. -/
theorem HasDirichletGrad.integral_eq {v : E3 → ℝ} {V : E3 → E3} (hv : HasDirichletGrad v V) (h₁ : AEStronglyMeasurable v volume)
    (h₂ : AEStronglyMeasurable V volume) {F : E3 → E3} {f : E3 → ℝ} (hF : MemLp F 2 volume) (hf : MemLp f (6 / 5) volume)
    (hdiv : HasWeakDiv F f) :
    Integrable (fun x => ⟪F x, V x⟫) ∧ Integrable (fun x => f x * v x) ∧ ∫ x, ⟪F x, V x⟫ = -∫ x, f x * v x := by
 obtain ⟨hvL, hVL⟩ := hv.memLp h₁ h₂
 obtain ⟨P, hP, h6, h2⟩ := hv
 haveI := h65
 refine ⟨ibil binn hF hVL, i6 hf hvL, ?_⟩
 have a1 : Tendsto (fun n => ∫ x, ⟪F x, gr (P n) x⟫) atTop (𝓝 (∫ x, ⟪F x, V x⟫)) :=
  tbil binn hF (fun n => tgLp (hP n) 2) hVL h2
 have a2 : Tendsto (fun n => ∫ x, f x * P n x) atTop (𝓝 (∫ x, f x * v x)) :=
  tbil bmul hf (fun n => tLp (hP n) 6) hvL h6
 have key : ∀ n, ∫ x, ⟪F x, gr (P n) x⟫ = -∫ x, f x * P n x := fun n =>
  (integral_congr_ae (ae_of_all _ fun x => ing (P n) x (F x))).trans (hdiv.2.2 (P n) (hP n))
 have a1' : Tendsto (fun n => -∫ x, f x * P n x) atTop (𝓝 (∫ x, ⟪F x, V x⟫)) := a1.congr key
 exact tendsto_nhds_unique a1' a2.neg
private lemma ap {u : Fn} (hu : ContDiff ℝ 1 u) (hc : cS u)
  {y0 : ℝ} (hy0 : 0 < y0) :
  ∃ P : Fn, IsTest P ∧ (∀ x, ‖P x - u x‖ ≤ y0) ∧ (∀ x, ‖gr P x - gr u x‖ ≤ y0) ∧
   Function.support P ⊆ Metric.cthickening 1 (tsupport u) := by
 have hdf : Continuous (D u) := hu.continuous_fderiv one_ne_zero
 obtain ⟨r1, hr1, h₁⟩ :=
  Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hu.continuous) y0 hy0
 obtain ⟨r2, hr2, h₂⟩ :=
  Metric.uniformContinuous_iff.mp ((hc.fderiv ℝ).uniformContinuous_of_continuous hdf) y0 hy0
 obtain ⟨r, hr, hra, hrb, hrc⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ r1 ∧ r ≤ r2 :=
  ⟨min 1 (min r1 r2), lt_min one_pos (lt_min hr1 hr2), min_le_left _ _,
   (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
 obtain ⟨X, hX⟩ : ∃ X : ContDiffBump (0 : E3), X.rOut = r :=
  ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, rfl⟩
 have hb : ∀ x y : E3, y ∈ Metric.ball x X.rOut → dist y x < r := by
  intro x y hy
  rw [← hX]
  exact Metric.mem_ball.mp hy
 obtain ⟨P, hD⟩ : ∃ P : Fn, P = convolution (X.normed vol) u
   (lsmul ℝ ℝ) vol := ⟨_, rfl⟩
 have hs : ContDiff ℝ ∞ P := by
  rw [hD]
  exact X.hasCompactSupport_normed.contDiff_convolution_left _ X.contDiff_normed
   hu.continuous.locallyIntegrable
 have hfd : ∀ x, D P x = convolution (X.normed vol) (D u)
   (lsmul ℝ ℝ) vol x := by
  intro x
  have h := (hc.hasFDerivAt_convolution_right (μ := vol)
   (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
   (X.continuous_normed (μ := vol)).locallyIntegrable hu x).fderiv
  rw [hD]
  refine h.trans ?_
  refine integral_congr_ae (ae_of_all _ fun t => ContinuousLinearMap.ext fun w => ?_)
  first | rfl | simp [ContinuousLinearMap.precompR]
 have hz : ∀ x, x ∉ Metric.cthickening 1 (tsupport u) → P x = 0 := by
  intro x hx
  have h0 : ∀ y ∈ Metric.ball x X.rOut, u y = 0 := by
   intro y hy
   by_contra hne
   apply hx
   refine Metric.mem_cthickening_of_dist_le x y 1 _
    (subset_tsupport u (Function.mem_support.mpr hne)) ?_
   rw [dist_comm]
   exact ((hb x y hy).trans_le hra).le
  have hx0 : u x = 0 := h0 x (Metric.mem_ball_self X.rOut_pos)
  have h3 : P x = u x := by
   rw [hD]
   exact X.normed_convolution_eq_right fun y hy => (h0 y hy).trans hx0.symm
  rw [h3, hx0]
 refine ⟨P, ⟨hs, HasCompactSupport.intro (hc.isCompact.cthickening) hz⟩,
  fun x => ?_, fun x => ?_, fun x hx => ?_⟩
 ·rw [← dist_eq_norm, hD]
  exact X.dist_normed_convolution_le hu.continuous.aestronglyMeasurable fun y hy =>
   (h₁ ((hb x y hy).trans_le hrb)).le
 ·rw [ngs, ← dist_eq_norm, hfd x]
  exact X.dist_normed_convolution_le hdf.aestronglyMeasurable fun y hy =>
   (h₂ ((hb x y hy).trans_le hrc)).le
 ·by_contra hx'
  exact Function.mem_support.mp hx (hz x hx')
private lemma apx {u : Fn} (hu : ContDiff ℝ 1 u) (hc : cS u)
  {ε : ℝ} (hε : 0 < ε) :
  ∃ P : Fn, IsTest P ∧ eL (P ~- u) 6 ≤ ofReal ε ∧ eL (gr P ~- gr u) 2 ≤ ofReal ε := by
 obtain ⟨K, hk⟩ : ∃ K : Set E3, K = Metric.cthickening 1 (tsupport u) := ⟨_, rfl⟩
 have hK : IsCompact K := by
  rw [hk]
  exact hc.isCompact.cthickening
 have huK : tsupport u ⊆ K := by
  rw [hk]
  exact Metric.self_subset_cthickening _
 have hfin : ∀ p : Rx, (vol K) ^ (1 / p.toReal) ≠ ⊤ := fun p =>
  ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) hK.measure_lt_top.ne
 obtain ⟨M, hm⟩ : ∃ M : Rx, M = (vol K) ^ (1 / (6 : Rx).toReal) +
   (vol K) ^ (1 / (2 : Rx).toReal) := ⟨_, rfl⟩
 have hM : M ≠ ⊤ := by
  rw [hm]
  exact ENNReal.add_ne_top.mpr ⟨hfin 6, hfin 2⟩
 have hm1 : 0 < M.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := M)]
 have hy0 : 0 < ε / (M.toReal + 1) := div_pos hε hm1
 have hY : ofReal (ε / (M.toReal + 1)) * M ≤ ofReal ε := by
  have h1 : ε / (M.toReal + 1) * M.toReal ≤ ε := by
   rw [div_mul_eq_mul_div, div_le_iff₀ hm1]
   nlinarith
  have h2 := ENNReal.ofReal_le_ofReal h1
  rwa [ENNReal.ofReal_mul hy0.le, ENNReal.ofReal_toReal hM] at h2
 obtain ⟨P, hP, h1, h2, h3⟩ := ap hu hc hy0
 rw [← hk] at h3
 have hcl : tsupport P ⊆ K := closure_minimal h3 hK.isClosed
 refine ⟨P, hP, ?_, ?_⟩
 ·have h := eLpNorm_sub_le_of_dist_bdd (p := 6) (f := P) (g := u) vol ENNReal.ofNat_ne_top
   hK.measurableSet.nullMeasurableSet hy0.le
   (hP.1.continuous.sub hu.continuous).aestronglyMeasurable
   (fun x => by rw [dist_eq_norm]; exact h1 x) h3 ((subset_tsupport u).trans huK)
  refine le_trans h (le_trans (mul_le_mul' le_rfl ?_) hY)
  rw [hm]
  exact le_self_add
 ·have h := eLpNorm_sub_le_of_dist_bdd (p := 2) (f := gr P) (g := gr u)
   vol ENNReal.ofNat_ne_top
   hK.measurableSet.nullMeasurableSet hy0.le
   ((cg (tC1 hP)).sub (cg hu)).aestronglyMeasurable
   (fun x => by rw [dist_eq_norm]; exact h2 x)
   ((sg P).trans hcl) ((sg u).trans huK)
  refine le_trans h (le_trans (mul_le_mul' le_rfl ?_) hY)
  rw [hm]
  exact le_add_self
private lemma eS : ∃ s : ℕ → ℝ, (∀ n : ℕ, 0 < s n ∧ s n ≤ 1 ∧ s n * (n : ℝ) ≤ 1) ∧
  T0 s := by
 have hp : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
 refine ⟨fun n => 1 / ((n : ℝ) + 1), fun n => ⟨one_div_pos.mpr (hp n),
  (div_le_one (hp n)).mpr ?_, ?_⟩, tendsto_one_div_add_atTop_nhds_zero_nat⟩
 ·linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
 ·show 1 / ((n : ℝ) + 1) * (n : ℝ) ≤ 1
  rw [div_mul_eq_mul_div, div_le_one (hp n)]
  linarith
private lemma dom {w : ℕ → E3 → G} {K : ℝ} (k : ℕ) (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
  (hk : 3 < (k : ℝ) * p.toReal) (hw : ∀ n, Continuous (w n))
  (hb : ∀ n x, ‖w n x‖ ≤ K / J x ^ k) (h0 : ∀ (n : ℕ) x, ‖x‖ < (n : ℝ) → w n x = 0) :
  T0 (fun n => eL (w n) p) := by
 have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
 have h1 : ∀ x : E3, 0 < J x := fun x => by positivity
 have hK : 0 ≤ K := by
  have h := (norm_nonneg _).trans (hb 0 0)
  rwa [norm_zero, add_zero, one_pow, div_one] at h
 have hi : Integrable (fun x : E3 => (K / J x ^ k) ^ p.toReal) vol := by
  have h2 : (Module.finrank ℝ E3 : ℝ) < (k : ℝ) * p.toReal := by
   rw [fr3]
   exact_mod_cast hk
  refine ((integrable_one_add_norm (μ := vol) h2).const_mul (K ^ p.toReal)).congr
   (ae_of_all _ fun x => ?_)
  show K ^ p.toReal * J x ^ (-((k : ℝ) * p.toReal)) = (K / J x ^ k) ^ p.toReal
  rw [Real.div_rpow hK (pow_nonneg (h1 x).le k), Real.rpow_neg (h1 x).le,
   Real.rpow_mul (h1 x).le, Real.rpow_natCast, div_eq_mul_inv]
 have hl : Tendsto (fun n => ∫⁻ x, ‖w n x‖ₑ ^ p.toReal ∂vol) atTop (𝓝 (∫⁻ _ : E3, 0 ∂vol)) := by
  refine tendsto_lintegral_of_dominated_convergence
   (fun x => ofReal ((K / J x ^ k) ^ p.toReal))
   (fun n => (hw n).enorm.measurable.pow_const _) (fun n => ae_of_all _ fun x => ?_)
   hi.lintegral_lt_top.ne (ae_of_all _ fun x => ?_)
  ·show ‖w n x‖ₑ ^ p.toReal ≤ ofReal ((K / J x ^ k) ^ p.toReal)
   rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
   exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (hb n x) hr.le)
  ·obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [eventually_ge_atTop N] with n hn
   show (0 : Rx) = ‖w n x‖ₑ ^ p.toReal
   rw [h0 n x (hN.trans_le (Nat.cast_le.mpr hn)), enorm_zero, ENNReal.zero_rpow_of_pos hr]
 rw [lintegral_zero] at hl
 have h := hl.ennrpow_const (1 / p.toReal)
 rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr)] at h
 exact h.congr fun n =>
  (eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt (hw n).aestronglyMeasurable).symm
private lemma eB : ∃ (g : Fn) (M : ℝ), ContDiff ℝ 1 g ∧ cS g ∧
  (∀ y, |g y - 1| ≤ 1) ∧ (∀ y, ‖y‖ < 1 → g =ᶠ[𝓝 y] fun _ => 1) ∧
  (∀ y, ‖D g y‖ ≤ M) ∧ ∀ y, D g y ≠ 0 → ‖y‖ ≤ 2 := by
 obtain ⟨g, h1, h2⟩ : ∃ g : ContDiffBump (0 : E3), g.rIn = 1 ∧ g.rOut = 2 :=
  ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl, rfl⟩
 have gd : ContDiff ℝ 1 (⇑g) := by
  first | exact g.contDiff | exact_mod_cast g.contDiff (n := 1)
 obtain ⟨M, hM⟩ := (g.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
  (gd.continuous_fderiv one_ne_zero)
 refine ⟨⇑g, M, gd, g.hasCompactSupport, fun y => ?_, fun y hy => ?_, hM, fun y hy => ?_⟩
 ·have a := g.nonneg' y
  have b : g y ≤ 1 := g.le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩
 ·refine g.eventuallyEq_one_of_mem_ball ?_
  rw [h1]
  exact mem_ball_zero_iff.mpr hy
 ·have h := support_fderiv_subset ℝ (Function.mem_support.mpr hy)
  rw [g.tsupport_eq, h2] at h
  exact mem_closedBall_zero_iff.mp h
private lemma eC {v : Fn} (hv : ContDiff ℝ 1 v) {C : ℝ}
  (h : ∀ x, |v x| ≤ C / J x ∧ ‖D v x‖ ≤ C / J x ^ 2) :
  ∃ u : ℕ → Fn, (∀ n, ContDiff ℝ 1 (u n)) ∧ (∀ n, cS (u n)) ∧
   T0 (fun n => eL (u n ~- v) 6) ∧
   T0 (fun n => eL (gr (u n) ~- gr v) 2) := by
 obtain ⟨g, M, gd, gc, gb, g1, hM, g2⟩ := eB
 obtain ⟨s, hs, -⟩ := eS
 obtain ⟨u, hu⟩ : ∃ u : ℕ → Fn, ∀ n, u n = fun x => g (s n • x) * v x :=
  ⟨fun n x => g (s n • x) * v x, fun _ => rfl⟩
 have hgs : ∀ n, ContDiff ℝ 1 fun x : E3 => g (s n • x) := fun n =>
  gd.comp (contDiff_id.const_smul (s n))
 have hu1 : ∀ n, ContDiff ℝ 1 (u n) := fun n => by
  rw [hu n]
  exact (hgs n).mul hv
 have huc : ∀ n, cS (u n) := fun n => by
  rw [hu n]
  exact (gc.comp_smul (hs n).1.ne').mul_right (f' := v)
 have hn : ∀ n (x : E3), ‖s n • x‖ = s n * ‖x‖ := fun n x => by
  rw [norm_smul, Real.norm_of_nonneg (hs n).1.le]
 have he : ∀ (n : ℕ) (x : E3), ‖x‖ < (n : ℝ) → g (s n • x) = 1 ∧ D g (s n • x) = 0 := by
  intro n x hx
  have h1 := g1 (s n • x) (by
   rw [hn]
   exact (mul_lt_mul_of_pos_left hx (hs n).1).trans_le (hs n).2.2)
  exact ⟨h1.eq_of_nhds, h1.fderiv_eq.trans (fderiv_const_apply (1 : ℝ))⟩
 have e1 : ∀ n x, u n x - v x = (g (s n • x) - 1) * v x := fun n x => by
  simp only [hu]
  ring
 have hd : ∀ n x, D (u n) x - D v x =
   (g (s n • x) - 1) • D v x + v x • (s n • D g (s n • x)) := by
  intro n x
  have e : D (u n) x =
    g (s n • x) • D v x + v x • (s n • D g (s n • x)) := by
   rw [← fderiv_comp_smul (𝕜 := ℝ) (f := g) (x := x) (s n), hu n]
   exact fderiv_fun_mul ((hgs n).differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
  rw [e, sub_smul, one_smul]
  abel
 have b1 : ∀ n x, ‖u n x - v x‖ ≤ C / J x ^ 1 := fun n x => by
  rw [e1, Real.norm_eq_abs, abs_mul, pow_one]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gb _)).trans (h x).1
 have b2 : ∀ n x, ‖gr (u n) x - gr v x‖ ≤ (C + C * (3 * M)) / J x ^ 2 := by
  intro n x
  have hT : 0 < J x := by positivity
  have hA := hM (s n • x)
  have hA0 := norm_nonneg (D g (s n • x))
  have hsA : s n * ‖D g (s n • x)‖ ≤ 3 * M / J x := by
   rw [le_div_iff₀ hT]
   by_cases hz : D g (s n • x) = 0
   ·have hM0 := hA0.trans hA
    rw [hz, norm_zero, mul_zero, zero_mul]
    linarith
   ·have hy := g2 _ hz
    rw [hn] at hy
    have h3 : s n * J x ≤ 3 := by linarith [(hs n).2.1]
    linarith [mul_le_mul h3 hA hA0 (by norm_num : (0 : ℝ) ≤ 3)]
  rw [ngs, hd n x]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hs n).1.le, Real.norm_eq_abs,
   Real.norm_eq_abs]
  refine (add_le_add
   ((mul_le_of_le_one_left (norm_nonneg (D v x)) (gb (s n • x))).trans (h x).2)
   (mul_le_mul (h x).1 hsA (mul_nonneg (hs n).1.le hA0)
    ((abs_nonneg _).trans (h x).1))).trans (le_of_eq ?_)
  rw [div_mul_div_comm, ← pow_two (J x), ← add_div]
 exact ⟨u, hu1, huc,
  dom (w := fun n => u n ~- v) 1 (by norm_num) ENNReal.ofNat_ne_top (by norm_num)
   (fun n => (hu1 n).continuous.sub hv.continuous) b1
   fun n x hx => by
    show u n x - v x = 0
    rw [e1, (he n x hx).1, sub_self, zero_mul],
  dom (w := fun n => gr (u n) ~- gr v) 2 (by norm_num) ENNReal.ofNat_ne_top
   (by norm_num) (fun n => (cg (hu1 n)).sub (cg hv)) b2 fun n x hx => by
    show gr (u n) x - gr v x = 0
    rw [← norm_eq_zero, ngs, hd n x, (he n x hx).1, (he n x hx).2, sub_self, zero_smul,
     smul_zero, smul_zero, add_zero, norm_zero]⟩

/-- A continuously differentiable function that decays like `1 / |x|`, with a gradient that decays like `1 / |x|²`, is such a limit. -/
theorem hasDirichletGrad_of_decay {v : E3 → ℝ} (hv : ContDiff ℝ 1 v) {C : ℝ}
    (h : ∀ x, |v x| ≤ C / (1 + ‖x‖) ∧ ‖fderiv ℝ v x‖ ≤ C / (1 + ‖x‖) ^ 2) : HasDirichletGrad v (gradient v) := by
 obtain ⟨u, hu1, huc, h6, h2⟩ := eC hv h
 obtain ⟨s, hs, hsl⟩ := eS
 choose P hP hP6 hP2 using fun n => apx (hu1 n) (huc n) (hs n).1
 have hs' : T0 (fun n => ofReal (s n)) := by
  have h0 := ENNReal.tendsto_ofReal hsl
  rwa [ENNReal.ofReal_zero] at h0
 refine ⟨P, hP, ?_, ?_⟩
 ·have hl := hs'.add h6
  rw [add_zero] at hl
  exact tz hl fun n => (tri (by norm_num) (P n) (u n) v).trans (add_le_add (hP6 n) le_rfl)
 ·have hl := hs'.add h2
  rw [add_zero] at hl
  exact tz hl fun n => (tri (by norm_num) (gr (P n)) (gr (u n)) (gr v)).trans
   (add_le_add (hP2 n) le_rfl)

theorem HasDirichletGrad.congr {v w : E3 → ℝ} {V W : E3 → E3} (hv : HasDirichletGrad v V) (h₁ : v =ᵐ[volume] w)
    (h₂ : V =ᵐ[volume] W) : HasDirichletGrad w W := by
 obtain ⟨P, hP, h6, h2⟩ := hv
 exact ⟨P, hP, h6.congr fun n => eLpNorm_congr_ae (h₁.mono fun x hx => by simp only [hx]),
  h2.congr fun n => eLpNorm_congr_ae (h₂.mono fun x hx => by simp only [hx])⟩

theorem HasDirichletGrad.sub {v w : E3 → ℝ} {V W : E3 → E3} (hv : HasDirichletGrad v V) (hw : HasDirichletGrad w W)
    (h₁ : AEStronglyMeasurable v volume) (h₂ : AEStronglyMeasurable V volume) (h₃ : AEStronglyMeasurable w volume)
    (h₄ : AEStronglyMeasurable W volume) : HasDirichletGrad (fun x => v x - w x) (fun x => V x - W x) := by
 obtain ⟨P, hP, h6, h2⟩ := hv
 obtain ⟨Q, hQ, k6, k2⟩ := hw
 refine ⟨fun n x => P n x - Q n x, fun n => tsub (hP n) (hQ n), ?_, ?_⟩
 ·have hl := h6.add k6
  rw [add_zero] at hl
  exact tz hl fun n => tri2 (by norm_num) (P n) (Q n) v w
 ·have hl := h2.add k2
  rw [add_zero] at hl
  refine tz hl fun n => ?_
  refine cl (tri2 (by norm_num) (gr (P n)) (gr (Q n)) V W) fun x => ?_
  show gr (P n ~- Q n) x - (V x - W x) =
   (gr (P n) x - gr (Q n) x) - (V x - W x)
  rw [gsub (hP n) (hQ n)]
private lemma aS {T H : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (g : T →ₗ[ℝ] H)
  (l : T →ₗ[ℝ] ℝ) (K : ℝ) (hK : ∀ t, |l t| ≤ K * ‖g t‖) :
  ∃ (V : H) (t : ℕ → T), Tendsto (fun n => g (t n)) atTop (𝓝 V) ∧ ∀ r, ⟪V, g r⟫ = l r := by
 obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
 have hs' : ∀ y : rg g, g (s y) = (y : H) := fun y =>
  congrArg Subtype.val (LinearMap.congr_fun hs y)
 have hl : ∀ t, l (s (g.rangeRestrict t)) = l t := by
  intro t
  have h1 : g (t - s (g.rangeRestrict t)) = 0 := by
   rw [map_sub, hs']
   exact sub_self (g t)
  have h2 := hK (t - s (g.rangeRestrict t))
  rw [h1, norm_zero, mul_zero] at h2
  have h3 : l (t - s (g.rangeRestrict t)) = 0 := abs_nonpos_iff.mp h2
  rw [map_sub] at h3
  linarith
 have hb : ∀ y : rg g, ‖(l ∘ₗ s) y‖ ≤ K * ‖y‖ := by
  intro y
  have h := hK (s y)
  rw [hs'] at h
  exact h
 obtain ⟨F, hF, -⟩ := exists_extension_norm_eq (𝕜 := ℝ) (rg g)
  ((l ∘ₗ s).mkContinuous K hb)
 obtain ⟨V0, hV0⟩ : ∃ V0 : H, ∀ t, ⟪V0, g t⟫ = l t := by
  refine ⟨(InnerProductSpace.toDual ℝ H).symm F, fun t => ?_⟩
  exact Eq.trans InnerProductSpace.toDual_symm_apply ((hF (g.rangeRestrict t)).trans (hl t))
 obtain ⟨V, hV, z, hz, hVz⟩ :=
  (rg g).topologicalClosure.exists_add_mem_mem_orthogonal V0
 have hV' : ∀ t, ⟪V, g t⟫ = l t := by
  intro t
  have h1 : ⟪z, g t⟫ = 0 := by
   rw [real_inner_comm]
   exact (Submodule.mem_orthogonal _ _).mp hz (g t)
    ((rg g).le_topologicalClosure (LinearMap.mem_range_self g t))
  have h2 := hV0 t
  rw [hVz, inner_add_left, h1, add_zero] at h2
  exact h2
 have hcl : V ∈ closure (rg g : Set H) := by
  rw [← Submodule.topologicalClosure_coe]
  exact hV
 obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
 have hu' : ∀ n, ∃ t, g t = u n := fun n => LinearMap.mem_range.mp (hu n)
 choose t ht using hu'
 exact ⟨V, t, hlim.congr fun n => (ht n).symm, hV'⟩
private lemma eT : ∃ T : Submodule ℝ Fn, ∀ P, P ∈ T ↔ IsTest P :=
 ⟨{carrier := {P | IsTest P}
   add_mem' := fun ha hb => tadd ha hb
   zero_mem' := t0
   smul_mem' := fun c _ ha => tsm c ha }, fun _ => Iff.rfl⟩

/-- For a density in `L^(6/5)` there is a limit of test functions whose gradient has the divergence `-4 π ρ`. -/
theorem exists_dirichlet_solution {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) :
    ∃ (v : E3 → ℝ) (V : E3 → E3), MemLp v 6 volume ∧ MemLp V 2 volume ∧ HasDirichletGrad v V ∧
      ∀ φ : E3 → ℝ, IsTest φ → ∫ x, fderiv ℝ φ x (V x) = 4 * Real.pi * ∫ x, ρ x * φ x := by
 haveI : Fact ((1 : Rx) ≤ 6) := ⟨by norm_num⟩
 obtain ⟨C, hC⟩ := sob
 obtain ⟨T, hT⟩ := eT
 have hT' : ∀ t : T, IsTest t.1 := fun t => (hT _).mp t.2
 have hLg : ∀ t : T, mL (gr t.1) 2 := fun t =>
  tgLp (hT' t) 2
 have hL6 : ∀ t : T, mL t.1 6 := fun t => tLp (hT' t) 6
 let g : T →ₗ[ℝ] Lp E3 2 vol :=
  {toFun := fun t => (hLg t).toLp (gr t.1)
   map_add' := fun a b =>
    (MemLp.toLp_congr (hLg (a + b)) ((hLg a).add (hLg b)) (ae_of_all _ fun x =>
     gadd (hT' a) (hT' b))).trans (MemLp.toLp_add (hLg a) (hLg b))
   map_smul' := fun c a =>
    (MemLp.toLp_congr (hLg (c • a)) ((hLg a).const_smul c) (ae_of_all _ fun x =>
     gsm c (hT' a))).trans (MemLp.toLp_const_smul c (hLg a)) }
 let l : T →ₗ[ℝ] ℝ :=
  {toFun := fun t => κ * ∫ x, ρ x * t.1 x
   map_add' := by
    intro a b
    show κ * (∫ x, ρ x * (a + b : T).1 x) =
     κ * (∫ x, ρ x * a.1 x) + κ * ∫ x, ρ x * b.1 x
    rw [← mul_add, ← integral_add (i6 hρ (hL6 a)) (i6 hρ (hL6 b))]
    exact congrArg (fun r => κ * r)
     (integral_congr_ae (ae_of_all _ fun x => mul_add (ρ x) (a.1 x) (b.1 x)))
   map_smul' := by
    intro c a
    show κ * (∫ x, ρ x * (c • a : T).1 x) = c * (κ * ∫ x, ρ x * a.1 x)
    rw [mul_left_comm, ← integral_const_mul c]
    exact congrArg (fun r => κ * r)
     (integral_congr_ae (ae_of_all _ fun x => mul_left_comm (ρ x) c (a.1 x))) }
 have hπ : 0 < κ := by positivity
 have hK : ∀ t : T, |l t| ≤
   κ * ((eL ρ (6 / 5)).toReal * C) * ‖g t‖ := by
  intro t
  have hn : ‖g t‖ = (eL (gr t.1) 2).toReal := Lp.norm_toLp _ (hLg t)
  have h1 := ile hρ (hL6 t) (hLg t).eLpNorm_ne_top (hC _ (hT' t))
  have h2 : |l t| = κ * |∫ x, ρ x * t.1 x| := by
   show |κ * ∫ x, ρ x * t.1 x| = _
   rw [abs_mul, abs_of_pos hπ]
  rw [h2, hn]
  refine (mul_le_mul_of_nonneg_left h1 hπ.le).trans (le_of_eq ?_)
  ring
 obtain ⟨V, t, htV, hV⟩ := aS g l _ hK
 let U : ℕ → Lp ℝ 6 vol := fun n => (hL6 (t n)).toLp (t n).1
 have hd : ∀ m n, dist (U m) (U n) ≤ C * dist (g (t m)) (g (t n)) := by
  intro m n
  have hU : edist (U m) (U n) =
    eL ((t m).1 - (t n).1) 6 := Lp.edist_toLp_toLp _ _ (hL6 (t m)) (hL6 (t n))
  have hG : edist (g (t m)) (g (t n)) =
    eL (gr (t m).1 - gr (t n).1) 2 :=
   Lp.edist_toLp_toLp _ _ (hLg (t m)) (hLg (t n))
  have h1 : edist (U m) (U n) ≤ (C : Rx) * edist (g (t m)) (g (t n)) := by
   rw [hU, hG]
   exact (hC _ (tsub (hT' (t m)) (hT' (t n)))).trans (mul_le_mul' le_rfl
    (cl (g := gr (t m).1 - gr (t n).1) le_rfl fun x => gsub (hT' (t m)) (hT' (t n))))
  have h2 := ENNReal.toReal_mono
   (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) h1
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h2
  rw [dist_edist (U m), dist_edist (g (t m))]
  exact h2
 have hUc : CauchySeq U := by
  have h := (cauchySeq_iff_tendsto_dist_atTop_0.mp htV.cauchySeq).const_mul (C : ℝ)
  rw [mul_zero] at h
  exact cauchySeq_iff_tendsto_dist_atTop_0.mpr
   (squeeze_zero (fun _ => dist_nonneg) (fun q => hd q.1 q.2) h)
 obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hUc
 refine ⟨v, V, Lp.memLp v, Lp.memLp V,
  ⟨fun n => (t n).1, fun n => hT' (t n), ?_, ?_⟩, ?_⟩
 ·have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hv
  exact h1.congr fun n => eLpNorm_congr_ae
   ((hL6 (t n)).coeFn_toLp.mono fun x hx => congrArg (fun r => r - v x) hx)
 ·have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp htV
  exact h1.congr fun n => eLpNorm_congr_ae
   ((hLg (t n)).coeFn_toLp.mono fun x hx => congrArg (fun r => r - V x) hx)
 ·intro P hP
  refine Eq.trans ?_ (hV ⟨P, (hT P).mpr hP⟩)
  refine Eq.trans (integral_congr_ae ?_) (L2.inner_def _ _).symm
  filter_upwards [(hLg ⟨P, (hT P).mpr hP⟩).coeFn_toLp] with x hx
  exact (ing P x (V x)).symm.trans (congrArg (fun r : E3 => ⟪V x, r⟫) hx.symm)

end MagneticThreshold

end
