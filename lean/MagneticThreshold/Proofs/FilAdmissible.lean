/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Frozen
public import MagneticThreshold.Proofs.FilASmall

/-! # Which loads allow a finite energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-! ### The plane as a product of two lines -/

private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma e2_abs_zero_le_norm (x : E2) : |x 0| ≤ ‖x‖ := by
  have h := e2_norm_sq x
  nlinarith [sq_abs (x 0), sq_nonneg (x 1), abs_nonneg (x 0), norm_nonneg x]

private lemma e2_abs_one_le_norm (x : E2) : |x 1| ≤ ‖x‖ := by
  have h := e2_norm_sq x
  nlinarith [sq_abs (x 1), sq_nonneg (x 0), abs_nonneg (x 1), norm_nonneg x]

private lemma e2_norm_le_abs_add_abs (x : E2) : ‖x‖ ≤ |x 0| + |x 1| := by
  have h := e2_norm_sq x
  nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1), norm_nonneg x]

private lemma e2_mk_eq_add_smul (a b : ℝ) :
    (!₂[a, b] : E2) = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single, Pi.single_apply]

private def e2Equiv : E2 ≃ᵐ ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := !₂[p.1, p.2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    simp
  measurable_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable
  measurable_invFun := by
    have hc : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : E2)) := by
      simp_rw [e2_mk_eq_add_smul]
      exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
    exact hc.measurable

private lemma e2Equiv_mp : MeasurePreserving e2Equiv volume (volume.prod volume) := by
  have h := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  convert h using 1
  funext x
  first | rfl | simp [e2Equiv]

/-! ### The kernel of gravity -/

private lemma log_max_le_posLog (a b : ℝ) :
    Real.log (max 1 (max |a| b)) ≤ Real.posLog b + Real.posLog a := by
  have h1 : 0 ≤ Real.posLog b := by simp [Real.posLog]
  have h2 : 0 ≤ Real.posLog a := by simp [Real.posLog]
  rcases max_choice 1 (max |a| b) with h | h <;> rw [h]
  · simp [Real.log_one]; linarith
  · rcases max_choice |a| b with h' | h' <;> rw [h']
    · have : Real.log |a| ≤ Real.posLog a := by simp [Real.posLog]
      linarith
    · have : Real.log b ≤ Real.posLog b := by simp [Real.posLog]
      linarith

private lemma log_norm_sub_le (x y : E2) :
    Real.log ‖x - y‖ ≤ Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) := by
  have hx : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hy : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact add_nonneg (Real.log_nonneg (by linarith [norm_nonneg x]))
      (Real.log_nonneg (by linarith [norm_nonneg y]))
  · have hle : ‖x - y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
      have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      nlinarith [norm_nonneg x, norm_nonneg y]
    calc Real.log ‖x - y‖
        ≤ Real.log ((1 + ‖x‖) * (1 + ‖y‖)) := Real.log_le_log hpos hle
      _ = Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖) := Real.log_mul (ne_of_gt hx) (ne_of_gt hy)

private def kNear (z : E2) : ℝ :=
  if ‖z‖ < 1 then |Real.log ‖z‖| else 0

private lemma kNear_nonneg (z : E2) : 0 ≤ kNear z := by
  unfold kNear
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

private lemma kNear_measurable : Measurable kNear := by
  unfold kNear
  exact Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    (Real.measurable_log.comp continuous_norm.measurable).abs measurable_const

private lemma abs_log_norm_sub_le (x y : E2) :
    |Real.log ‖x - y‖| ≤ kNear (x - y) + (Real.log (1 + ‖x‖) + Real.log (1 + ‖y‖)) := by
  unfold kNear
  by_cases h : ‖x - y‖ < 1
  · simp only [h, ↓reduceIte]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖x‖ by linarith [norm_nonneg x]),
      Real.log_nonneg (show (1 : ℝ) ≤ 1 + ‖y‖ by linarith [norm_nonneg y])]
  · simp only [h, ↓reduceIte, zero_add]
    push Not at h
    rw [abs_of_nonneg (Real.log_nonneg h)]
    exact log_norm_sub_le x y

private lemma integrable_kNear : Integrable kNear volume := by
  refine ⟨kNear_measurable.aestronglyMeasurable, ?_⟩
  have h1 : ∀ z : E2, ‖kNear z‖ₑ ≤ (Metric.ball (0 : E2) 1).indicator (fun y => ENNReal.ofReal (1 / ‖(0 : E2) - y‖)) z := by
    intro z
    rw [Real.enorm_of_nonneg (kNear_nonneg z)]
    by_cases hz : ‖z‖ < 1
    · rw [indicator_of_mem (by simpa using hz), zero_sub, norm_neg, kNear, if_pos hz]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases (norm_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [abs_of_nonpos (Real.log_nonpos h0.le hz.le), ← Real.log_inv, one_div]
        have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
        linarith
    · rw [kNear, if_neg hz, ENNReal.ofReal_zero]; exact zero_le
  rw [HasFiniteIntegral]
  refine (lintegral_mono h1).trans_lt ?_
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet, FilA.lintegral_inv_ball 0 zero_le_one]
  exact ENNReal.ofReal_lt_top

/-- A bounded density with a finite logarithmic moment has a finite energy of gravity. -/
private lemma gravity_of_bounded {ρ : E2 → ℝ} (hm : Measurable ρ) (h₀ : ∀ x, 0 ≤ ρ x) (h₁ : ∀ x, ρ x ≤ 1) (hi : Integrable ρ)
    (hl : Integrable fun x => ρ x * Real.log (1 + ‖x‖)) :
    Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume) := by
  have hk : Measurable fun p : E2 × E2 => ρ p.1 * kNear (p.1 - p.2) :=
    (hm.comp measurable_fst).mul (kNear_measurable.comp (measurable_fst.sub measurable_snd))
  have hnear : Integrable (fun p : E2 × E2 => ρ p.1 * kNear (p.1 - p.2)) (volume.prod volume) := by
    rw [integrable_prod_iff hk.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => (integrable_kNear.comp_sub_left x).const_mul (ρ x), ?_⟩
    have e1 : ∀ x : E2, ∫ y : E2, ‖ρ x * kNear (x - y)‖ = ρ x * ∫ z : E2, kNear z := by
      intro x
      simp_rw [fun y : E2 => Real.norm_of_nonneg (mul_nonneg (h₀ x) (kNear_nonneg (x - y)))]
      rw [integral_const_mul, integral_sub_left_eq_self]
    simp_rw [e1]
    exact hi.mul_const _
  have hdom := hnear.add ((hl.mul_prod hi).add (hi.mul_prod hl))
  have hf : Measurable fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ :=
    ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul
      (Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)))
  refine hdom.mono' hf.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply]
  have h2 := mul_nonneg (h₀ p.1) (h₀ p.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
  have h3 := mul_le_mul_of_nonneg_left (abs_log_norm_sub_le p.1 p.2) h2
  have h4 : ρ p.1 * ρ p.2 * kNear (p.1 - p.2) ≤ ρ p.1 * kNear (p.1 - p.2) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h₀ _) (h₁ _)) (kNear_nonneg _)
  linarith

/-- The density `1` between the axis and the graph of `B₀ μ(B₀ x₁)`. -/
private def uniformDensity (B₀ : ℝ) (μ : ℝ → ℝ) (x : E2) : ℝ :=
  if 0 < x 1 ∧ x 1 ≤ B₀ * μ (B₀ * x 0) then 1 else 0

private lemma uniformDensity_nonneg (B₀ : ℝ) (μ : ℝ → ℝ) (x : E2) : 0 ≤ uniformDensity B₀ μ x := by
  unfold uniformDensity; split_ifs <;> norm_num

private lemma uniformDensity_le_one (B₀ : ℝ) (μ : ℝ → ℝ) (x : E2) : uniformDensity B₀ μ x ≤ 1 := by
  unfold uniformDensity; split_ifs <;> norm_num

private lemma uniformDensity_measurable (B₀ : ℝ) {μ : ℝ → ℝ} (hμm : Measurable μ) : Measurable (uniformDensity B₀ μ) := by
  have hx0 : Measurable (fun x : E2 => x 0) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable
  have hx1 : Measurable (fun x : E2 => x 1) := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable
  exact Measurable.ite ((measurableSet_lt measurable_const hx1).inter
    (measurableSet_le hx1 (measurable_const.mul (hμm.comp (measurable_const.mul hx0))))) measurable_const measurable_const

/-- Integrals against the uniform density of functions of the label. -/
private lemma uniformDensity_mul_integral {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμm : Measurable μ)
    {h : ℝ → ℝ} (hhm : Measurable h) (hh₀ : ∀ q, 0 ≤ h q) (hμh : Integrable fun q => μ q * h q) :
    Integrable (fun x : E2 => uniformDensity B₀ μ x * h (B₀ * x 0)) ∧
      ∫ x : E2, uniformDensity B₀ μ x * h (B₀ * x 0) = ∫ q, μ q * h q := by
  set F : ℝ × ℝ → ℝ := fun p => uniformDensity B₀ μ (e2Equiv.symm p) * h (B₀ * (e2Equiv.symm p) 0) with hF
  have hFm : Measurable F := ((uniformDensity_measurable B₀ hμm).comp e2Equiv.symm.measurable).mul
    (hhm.comp (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable.comp e2Equiv.symm.measurable)))
  have hF0 : ∀ p, 0 ≤ F p := fun p => mul_nonneg (uniformDensity_nonneg _ _ _) (hh₀ _)
  have hsl : ∀ s t : ℝ, F (s, t) = (Ioc 0 (B₀ * μ (B₀ * s))).indicator (fun _ => h (B₀ * s)) t := by
    intro s t
    have e0 : (e2Equiv.symm (s, t)) 0 = s := rfl
    have e1 : (e2Equiv.symm (s, t)) 1 = t := rfl
    simp only [hF, uniformDensity, e0, e1]
    by_cases ht : 0 < t ∧ t ≤ B₀ * μ (B₀ * s)
    · rw [if_pos ht, one_mul, indicator_of_mem (show t ∈ Ioc 0 (B₀ * μ (B₀ * s)) from ht)]
    · rw [if_neg ht, zero_mul, indicator_of_notMem (show t ∉ Ioc 0 (B₀ * μ (B₀ * s)) from ht)]
  have hin : ∀ s : ℝ, Integrable (fun t => F (s, t)) ∧ ∫ t, F (s, t) = B₀ * (μ (B₀ * s) * h (B₀ * s)) := by
    intro s
    simp_rw [hsl]
    refine ⟨(integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp [Real.volume_Ioc])), ?_⟩
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (mul_nonneg hB₀.le (hμ₀ _))]
    ring
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s => (hin s).1, ?_⟩
    simp_rw [fun s t => Real.norm_of_nonneg (hF0 (s, t)), fun s => (hin s).2]
    exact (hμh.comp_mul_left' hB₀.ne').const_mul B₀
  constructor
  · rw [← e2Equiv_mp.symm.integrable_comp_emb e2Equiv.symm.measurableEmbedding]
    exact hFi
  · rw [← e2Equiv_mp.symm.integral_comp' (g := fun x : E2 => uniformDensity B₀ μ x * h (B₀ * x 0))]
    change ∫ p, F p ∂(volume.prod volume) = _
    rw [integral_prod F hFi]
    simp_rw [fun s => (hin s).2]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun q => μ q * h q) B₀, smul_eq_mul, abs_of_pos (inv_pos.2 hB₀),
      mul_inv_cancel_left₀ hB₀.ne']

private lemma uniformDensity_log {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμm : Measurable μ) (hμ : Integrable μ)
    (h : IsAdmissibleLoad μ) : Integrable fun x : E2 => uniformDensity B₀ μ x * Real.log (1 + ‖x‖) := by
  set c : ℝ := Real.posLog B₀⁻¹ + Real.posLog B₀ + 2 * Real.log 2 with hc
  have hc0 : 0 ≤ c := by
    have h1 := Real.posLog_nonneg (x := B₀⁻¹)
    have h2 := Real.posLog_nonneg (x := B₀)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    positivity
  have hpl : Measurable Real.posLog := Real.continuous_posLog.measurable
  have h1 := (uniformDensity_mul_integral hB₀ hμ₀ hμm (h := fun q => c + (Real.posLog (μ q) + Real.posLog q))
    (measurable_const.add ((hpl.comp hμm).add hpl))
    (fun q => add_nonneg hc0 (add_nonneg Real.posLog_nonneg Real.posLog_nonneg))
    (((hμ.mul_const c).add h).congr (Eventually.of_forall fun q => by simp only [Pi.add_apply]; ring))).1
  refine h1.mono' ((uniformDensity_measurable B₀ hμm).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hx := norm_nonneg x
  rw [Real.norm_of_nonneg (mul_nonneg (uniformDensity_nonneg _ _ _) (Real.log_nonneg (by linarith)))]
  by_cases hs : 0 < x 1 ∧ x 1 ≤ B₀ * μ (B₀ * x 0)
  swap
  · simp [uniformDensity, hs]
  refine mul_le_mul_of_nonneg_left ?_ (uniformDensity_nonneg _ _ _)
  have h2 : 1 + ‖x‖ ≤ (1 + |x 0|) * (1 + x 1) := by
    have h3 := e2_norm_le_abs_add_abs x
    rw [abs_of_pos hs.1] at h3
    nlinarith [mul_nonneg (abs_nonneg (x 0)) hs.1.le]
  have h3 := Real.log_le_log (by linarith) h2
  rw [Real.log_mul (by positivity) (by linarith [hs.1])] at h3
  have h4 : Real.log (1 + |x 0|) ≤ Real.posLog (x 0) + Real.log 2 := by
    rw [← Real.posLog_abs (x 0)]; exact Real.log_one_add_le_posLog
  have h5 : Real.log (1 + x 1) ≤ Real.posLog (x 1) + Real.log 2 := Real.log_one_add_le_posLog
  have h6 : Real.posLog (x 0) ≤ Real.posLog B₀⁻¹ + Real.posLog (B₀ * x 0) := by
    have := Real.posLog_mul (x := B₀⁻¹) (y := B₀ * x 0)
    rwa [inv_mul_cancel_left₀ hB₀.ne'] at this
  have h7 : Real.posLog (x 1) ≤ Real.posLog B₀ + Real.posLog (μ (B₀ * x 0)) :=
    (Real.posLog_le_posLog (by linarith [hs.1]) hs.2).trans Real.posLog_mul
  linarith

private lemma det_id_fil : (ContinuousLinearMap.id ℝ E2).det = (1 : ℝ) :=
  LinearMap.det_id

/-- The uniform state, for a measurable load. -/
private lemma filament_uniform_measurable {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμm : Measurable μ) (hμ : Integrable μ)
    (h : IsAdmissibleLoad μ) : IsFilament B₀ μ (uniformDensity B₀ μ) (fun _ => B₀ • ey) id id := by
  have hm := uniformDensity_measurable B₀ hμm
  have hi : Integrable (uniformDensity B₀ μ) := by
    simpa using (uniformDensity_mul_integral hB₀ hμ₀ hμm (h := fun _ => 1) measurable_const (fun _ => zero_le_one) (by simpa using hμ)).1
  refine { deformation := ?_, field := ?_, field_sq := ?_, nonneg := uniformDensity_nonneg B₀ μ, integrable := hi, load := ?_, area := ?_,
           thermal := ?_, gravity := gravity_of_bounded hm (uniformDensity_nonneg B₀ μ) (uniformDensity_le_one B₀ μ) hi
             (uniformDensity_log hB₀ hμ₀ hμm hμ h) }
  · exact { lipschitz := ⟨1, LipschitzWith.id⟩, lipschitz_inv := ⟨1, LipschitzWith.id⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            det_pos := Eventually.of_forall fun a => by rw [fderiv_id, det_id_fil]; exact one_pos }
  · exact Eventually.of_forall fun a => by rw [fderiv_id, det_id_fil]; simp
  · simpa using (MemLp.zero : MemLp (0 : E2 → E2) 2 volume)
  · intro p q hpq
    have h1 := (uniformDensity_mul_integral hB₀ hμ₀ hμm (h := (Icc p q).indicator fun _ => 1)
      (measurable_const.indicator measurableSet_Icc) (fun s => indicator_nonneg (fun _ _ => zero_le_one) s)
      ((hμ.indicator (measurableSet_Icc (a := p) (b := q))).congr (Eventually.of_forall fun s => by
        by_cases hs : s ∈ Icc p q <;> simp only [indicator_of_mem, indicator_of_notMem, hs, not_false_eq_true, mul_one, mul_zero]))).2
    have hS : MeasurableSet {x | lineLabel B₀ id x ∈ Icc p q} :=
      (isClosed_Icc.preimage (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))).measurableSet
    rw [intervalIntegral.integral_of_le hpq, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc, ← integral_indicator hS]
    refine Eq.trans ?_ (h1.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e1 : x ∈ {x | lineLabel B₀ id x ∈ Icc p q} ↔ B₀ * x 0 ∈ Icc p q := Iff.rfl
      by_cases hs : B₀ * x 0 ∈ Icc p q
      · simp only [indicator_of_mem (e1.2 hs), indicator_of_mem hs, mul_one]
      · simp only [indicator_of_notMem fun h => hs (e1.1 h), indicator_of_notMem hs, mul_zero]
    · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Icc p q
      · simp only [indicator_of_mem hs, mul_one]
      · simp only [indicator_of_notMem hs, mul_zero]
  · refine (measure_mono fun x hx => ?_).trans_lt (hi.measure_ge_lt_top one_pos)
    have hx : 0 < uniformDensity B₀ μ x := hx
    change 1 ≤ uniformDensity B₀ μ x
    unfold uniformDensity at hx ⊢
    split_ifs at hx ⊢
    · exact le_rfl
    · exact absurd hx (lt_irrefl 0)
  · refine (integrable_zero E2 ℝ volume).congr (Eventually.of_forall fun x => ?_)
    simp only [uniformDensity]
    split_ifs <;> simp

/-- An admissible load is carried by a state in the uniform field. -/
theorem filament_uniform_state {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) (h : IsAdmissibleLoad μ) :
    ∃ ρ : E2 → ℝ, IsFilament B₀ μ ρ (fun _ => B₀ • ey) id id := by
  set ν : ℝ → ℝ := fun q => max 0 (hμ.aestronglyMeasurable.mk μ q) with hν
  have hνm : Measurable ν := measurable_const.max hμ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : μ =ᵐ[volume] ν := hμ.aestronglyMeasurable.ae_eq_mk.mono fun q hq => by
    simp only [hν, ← hq, max_eq_right (hμ₀ q)]
  have h1 := filament_uniform_measurable hB₀ (fun q => le_max_left _ _) hνm (hμ.congr hae)
    (Integrable.congr h (hae.mono fun q hq => by dsimp only; rw [hq]))
  refine ⟨_, { h1 with load := fun p q hpq => (h1.load p q hpq).trans ?_ }⟩
  exact intervalIntegral.integral_congr_ae (hae.mono fun q hq _ => hq.symm)

/-! ### Deformations -/

private lemma det_comp_fil (A C : E2 →L[ℝ] E2) : (A.comp C).det = A.det * C.det :=
  LinearMap.det_comp (A : E2 →ₗ[ℝ] E2) (C : E2 →ₗ[ℝ] E2)

private lemma fderiv_comp_ae_fil {X Y Z Z' : E2 → E2} (hX : IsDeformation X Y) (hZ : IsDeformation Z Z') :
    ∀ᵐ a, fderiv ℝ (Z ∘ X) a = (fderiv ℝ Z (X a)).comp (fderiv ℝ X a) := by
  obtain ⟨KX, hLX⟩ := hX.lipschitz
  obtain ⟨KZ, hLZ⟩ := hZ.lipschitz
  filter_upwards [hLX.ae_differentiableAt, (deformation_ae hX).1 hLZ.ae_differentiableAt] with a h1 h2
  exact fderiv_comp a h2 h1

private lemma deformation_comp_fil {X Y Z Z' : E2 → E2} (hX : IsDeformation X Y) (hZ : IsDeformation Z Z') :
    IsDeformation (Z ∘ X) (Y ∘ Z') where
  lipschitz := by
    obtain ⟨KX, hLX⟩ := hX.lipschitz
    obtain ⟨KZ, hLZ⟩ := hZ.lipschitz
    exact ⟨_, hLZ.comp hLX⟩
  lipschitz_inv := by
    obtain ⟨KX, hLX⟩ := hX.lipschitz_inv
    obtain ⟨KZ, hLZ⟩ := hZ.lipschitz_inv
    exact ⟨_, hLX.comp hLZ⟩
  left_inv := hZ.left_inv.comp hX.left_inv
  right_inv := hZ.right_inv.comp hX.right_inv
  det_pos := by
    filter_upwards [fderiv_comp_ae_fil hX hZ, hX.det_pos, (deformation_ae hX).1 hZ.det_pos] with a h1 h2 h3
    rw [h1, det_comp_fil]
    exact mul_pos h3 h2

private lemma measurableSet_label {B₀ : ℝ} {X Y : E2 → E2} (hX : IsDeformation X Y) (p q : ℝ) :
    MeasurableSet {x | lineLabel B₀ Y x ∈ Icc p q} := by
  obtain ⟨K, hL⟩ := hX.lipschitz_inv
  have h1 : Continuous fun x => lineLabel B₀ Y x :=
    continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hL.continuous)
  exact (isClosed_Icc.preimage h1).measurableSet

/-! ### The load of a state with finite energy -/

private lemma det_le_fil {K : ℝ≥0} {X : E2 → E2} (hL : LipschitzWith K X) (a : E2) : (fderiv ℝ X a).det ≤ (K : ℝ) ^ 2 := by
  set A := fderiv ℝ X a with hA
  have h1 : ‖A‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hL
  have h2 : A '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 (K : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    exact (A.le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans h1)
  have h3 := measure_mono (μ := (volume : Measure E2)) h2
  rw [Measure.addHaar_image_continuousLinearMap, Measure.addHaar_closedBall' _ _ K.coe_nonneg, finrank_euclideanSpace_fin] at h3
  have h4 : volume (Metric.closedBall (0 : E2) 1) ≠ 0 := (Metric.measure_closedBall_pos _ _ one_pos).ne'
  have h5 : volume (Metric.closedBall (0 : E2) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h6 := (ENNReal.mul_le_mul_iff_left h4 h5).1 h3
  exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6)

/-- Two integrable functions on the line with the same integrals over all intervals agree almost everywhere. -/
private lemma ae_eq_of_intervals {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ u v, u ≤ v → ∫ s in u..v, f s = ∫ s in u..v, g s) : f =ᵐ[volume] g := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable,
    LocallyIntegrable.ae_hasDerivAt_integral hg.locallyIntegrable] with x h1 h2
  have h3 : (fun y => ∫ t in (x - 1)..y, f t) =ᶠ[𝓝 x] fun y => ∫ t in (x - 1)..y, g t := by
    filter_upwards [lt_mem_nhds (show x - 1 < x by linarith)] with y hy
    exact h _ _ hy.le
  exact (h1 (x - 1)).unique ((h2 (x - 1)).congr_of_eventuallyEq h3)

/-- The pointwise bound behind the estimate of the load: `f ln₊ c ≤ f ln₊ f + 2 f ln (1 + |t|) + c / (1 + t²)`. -/
private lemma young_line {f c : ℝ} (hf : 0 ≤ f) (hc : 0 ≤ c) (t : ℝ) :
    f * Real.posLog c ≤ f * Real.posLog f + 2 * (f * Real.log (1 + |t|)) + c * (1 + t ^ 2)⁻¹ := by
  have ht : 0 < 1 + t ^ 2 := by positivity
  have h2 : Real.posLog c ≤ Real.posLog (c * (1 + t ^ 2)⁻¹) + Real.posLog (1 + t ^ 2) := by
    have := Real.posLog_mul (x := c * (1 + t ^ 2)⁻¹) (y := 1 + t ^ 2)
    rwa [inv_mul_cancel_right₀ ht.ne'] at this
  have h3 : Real.posLog (1 + t ^ 2) ≤ 2 * Real.log (1 + |t|) := by
    rw [Real.posLog_eq_log (by rw [abs_of_pos ht]; nlinarith [sq_nonneg t])]
    have h4 : Real.log ((1 + |t|) ^ 2) = 2 * Real.log (1 + |t|) := by rw [Real.log_pow]; norm_num
    rw [← h4]
    exact Real.log_le_log ht (by nlinarith [sq_abs t, abs_nonneg t])
  have h5 := FilA.young_posLog hf (show 0 ≤ c * (1 + t ^ 2)⁻¹ by positivity)
  have h6 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _)) hf
  linarith

/-- A finite energy of gravity gives a finite logarithmic moment. -/
private lemma log_moment {ρ : E2 → ℝ} (h₀ : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hg : Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume)) :
    Integrable fun x => ρ x * Real.log (1 + ‖x‖) := by
  have hm : Measurable fun x : E2 => Real.log (1 + ‖x‖) := by fun_prop
  by_cases hz : ρ =ᵐ[volume] 0
  · exact (integrable_zero E2 ℝ volume).congr (hz.mono fun x hx => by simp [hx])
  have h1 : ∃ᶠ y in ae volume, ¬ (ρ y = (0 : E2 → ℝ) y) := not_eventually.1 hz
  obtain ⟨y, hy0, hy⟩ := (h1.and_eventually hg.prod_left_ae).exists
  have hy0 : ρ y ≠ 0 := hy0
  have h3 : Integrable fun x => ρ x * |Real.log ‖x - y‖| := by
    refine (hy.norm.const_mul (ρ y)⁻¹).congr (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (h₀ x), abs_of_nonneg (h₀ y)]
    field_simp
  refine ((hi.mul_const (Real.log (1 + ‖y‖) + Real.log 2)).add h3).mono' (hi.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have hx := norm_nonneg x
  have hy' := norm_nonneg y
  have hxy := norm_nonneg (x - y)
  rw [Real.norm_of_nonneg (mul_nonneg (h₀ x) (Real.log_nonneg (by linarith))), Pi.add_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (h₀ x)
  have h4 : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
    have : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
    nlinarith [mul_nonneg hy' hxy]
  have h5 := Real.log_le_log (by linarith) h4
  rw [Real.log_mul (by positivity) (by positivity)] at h5
  have h6 : Real.log (1 + ‖x - y‖) ≤ Real.posLog ‖x - y‖ + Real.log 2 := Real.log_one_add_le_posLog
  have h7 : Real.posLog ‖x - y‖ ≤ |Real.log ‖x - y‖| := max_le (abs_nonneg _) (le_abs_self _)
  linarith

/-- The density seen from the uniform field has a finite thermal energy and a finite logarithmic moment. -/
private lemma pulled_moment {ρ : E2 → ℝ} {X Y : E2 → E2} (hX : IsDeformation X Y) (h₀ : ∀ x, 0 ≤ ρ x) (hi : Integrable ρ)
    (hth : Integrable fun x => ρ x * Real.log (ρ x)) (hl : Integrable fun x => ρ x * Real.log (1 + ‖x‖)) :
    Integrable fun a => (fderiv ℝ X a).det * ρ (X a) * (Real.posLog ((fderiv ℝ X a).det * ρ (X a)) + Real.log (1 + ‖a‖)) := by
  obtain ⟨K, hL⟩ := hX.lipschitz
  obtain ⟨K', hL'⟩ := hX.lipschitz_inv
  have hri : Integrable fun a => (fderiv ℝ X a).det * ρ (X a) := (deformation_integral hX ρ).1.1 hi
  have hp : Integrable fun x => ρ x * Real.posLog (ρ x) := by
    refine hth.pos_part.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.posLog, mul_max_of_nonneg _ _ (h₀ x), mul_zero, max_comm]
  have hG := (deformation_integral hX _).1.1 (hp.add hl)
  set D : ℝ := 1 + ‖Y 0‖ + K' with hD
  have hD1 : 1 ≤ D := by have := norm_nonneg (Y 0); have := K'.coe_nonneg; linarith
  have hm : Measurable fun x : E2 => Real.log (1 + ‖x‖) := by fun_prop
  refine ((hri.mul_const (Real.posLog ((K : ℝ) ^ 2) + Real.log D)).add hG).mono' (hri.aestronglyMeasurable.mul
    ((Real.continuous_posLog.comp_aestronglyMeasurable hri.aestronglyMeasurable).add hm.aestronglyMeasurable)) ?_
  filter_upwards [hX.det_pos] with a ha
  have hr0 : 0 ≤ (fderiv ℝ X a).det * ρ (X a) := mul_nonneg ha.le (h₀ _)
  have hna := norm_nonneg a
  have hnX := norm_nonneg (X a)
  rw [Real.norm_of_nonneg (mul_nonneg hr0 (add_nonneg Real.posLog_nonneg (Real.log_nonneg (by linarith))))]
  simp only [Pi.add_apply, smul_eq_mul]
  have h1 : Real.posLog ((fderiv ℝ X a).det * ρ (X a)) ≤ Real.posLog ((K : ℝ) ^ 2) + Real.posLog (ρ (X a)) :=
    Real.posLog_mul.trans (add_le_add_left (Real.posLog_le_posLog (by linarith) (det_le_fil hL a)) _)
  have h2 : 1 + ‖a‖ ≤ D * (1 + ‖X a‖) := by
    have h3 := hL'.dist_le_mul (X a) 0
    rw [hX.left_inv a, dist_eq_norm, dist_zero_right] at h3
    have h4 : ‖a‖ ≤ ‖a - Y 0‖ + ‖Y 0‖ := by simpa using norm_add_le (a - Y 0) (Y 0)
    have h5 := norm_nonneg (Y 0)
    have h6 := K'.coe_nonneg
    rw [hD]
    nlinarith [mul_nonneg h5 hnX]
  have h3 := Real.log_le_log (by linarith) h2
  rw [Real.log_mul (by positivity) (by positivity)] at h3
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h3) hr0
  linarith

/-- The mass of a bundle of lines, seen from the uniform field. -/
private lemma pulled_load {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} {ρ : E2 → ℝ} {B X Y : E2 → E2} (h : IsFilament B₀ μ ρ B X Y) {u v : ℝ} (huv : u ≤ v) :
    ∫ a, {a : E2 | a 0 ∈ Icc u v}.indicator (fun a => (fderiv ℝ X a).det * ρ (X a)) a = ∫ s in u..v, B₀ * μ (B₀ * s) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.mul_integral_comp_mul_left, ← h.load _ _ (mul_le_mul_of_nonneg_left huv hB₀.le),
    ← integral_indicator (measurableSet_label h.deformation _ _),
    (deformation_integral h.deformation ({x | lineLabel B₀ Y x ∈ Icc (B₀ * u) (B₀ * v)}.indicator ρ)).2]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have e1 : X a ∈ {x | lineLabel B₀ Y x ∈ Icc (B₀ * u) (B₀ * v)} ↔ a ∈ {a : E2 | a 0 ∈ Icc u v} := by
    change B₀ * (Y (X a)) 0 ∈ Icc (B₀ * u) (B₀ * v) ↔ a 0 ∈ Icc u v
    rw [h.deformation.left_inv a, mem_Icc, mem_Icc, mul_le_mul_iff_right₀ hB₀, mul_le_mul_iff_right₀ hB₀]
  by_cases hm : a ∈ {a : E2 | a 0 ∈ Icc u v}
  · simp only [indicator_of_mem hm, indicator_of_mem (e1.2 hm), smul_eq_mul]
  · simp only [indicator_of_notMem hm, indicator_of_notMem fun h => hm (e1.1 h), smul_zero]

/-- The load of a state with finite energy is admissible. -/
theorem filament_load_admissible {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) {ρ : E2 → ℝ} {B X Y : E2 → E2}
    (h : IsFilament B₀ μ ρ B X Y) : IsAdmissibleLoad μ := by
  set r : E2 → ℝ := fun a => (fderiv ℝ X a).det * ρ (X a) with hr
  have hri : Integrable r := (deformation_integral h.deformation ρ).1.1 h.integrable
  have hr0 : ∀ᵐ a, 0 ≤ r a := h.deformation.det_pos.mono fun a ha => mul_nonneg ha.le (h.nonneg _)
  have hrm : Integrable fun a => r a * (Real.posLog (r a) + Real.log (1 + ‖a‖)) :=
    pulled_moment h.deformation h.nonneg h.integrable h.thermal (log_moment h.nonneg h.integrable h.gravity)
  -- the plane as a product of two lines
  set R : ℝ × ℝ → ℝ := fun p => r (e2Equiv.symm p) with hR
  have hRi : Integrable R (volume.prod volume) :=
    (e2Equiv_mp.symm.integrable_comp_emb e2Equiv.symm.measurableEmbedding).2 hri
  have hRm : Integrable (fun p => R p * (Real.posLog (R p) + Real.log (1 + ‖e2Equiv.symm p‖))) (volume.prod volume) :=
    (e2Equiv_mp.symm.integrable_comp_emb e2Equiv.symm.measurableEmbedding).2 hrm
  have hR0 : ∀ᵐ p ∂(volume.prod volume), 0 ≤ R p := e2Equiv_mp.symm.quasiMeasurePreserving.ae hr0
  set σ : ℝ → ℝ := fun s => ∫ t, R (s, t) with hσ
  have hσi : Integrable σ := hRi.integral_prod_left
  have hσ0 : ∀ᵐ s, 0 ≤ σ s := (Measure.ae_ae_of_ae_prod hR0).mono fun s hs => integral_nonneg_of_ae hs
  -- the mass per line is the load
  have hσμ : σ =ᵐ[volume] fun s => B₀ * μ (B₀ * s) := by
    refine ae_eq_of_intervals hσi ((hμ.comp_mul_left' hB₀.ne').const_mul B₀) fun u v huv => ?_
    rw [← pulled_load hB₀ h huv, ← e2Equiv_mp.symm.integral_comp' (g := {a : E2 | a 0 ∈ Icc u v}.indicator r),
      intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
    have e1 : (fun p => {a : E2 | a 0 ∈ Icc u v}.indicator r (e2Equiv.symm p)) = (Icc u v ×ˢ (univ : Set ℝ)).indicator R := by
      funext p
      have e2 : e2Equiv.symm p ∈ {a : E2 | a 0 ∈ Icc u v} ↔ p ∈ Icc u v ×ˢ (univ : Set ℝ) :=
        ⟨fun hp => ⟨hp, mem_univ _⟩, fun hp => hp.1⟩
      by_cases hp : p ∈ Icc u v ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem hp, indicator_of_mem (e2.2 hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem fun h => hp (e2.1 h)]
    rw [e1, integral_indicator (measurableSet_Icc.prod MeasurableSet.univ), setIntegral_prod R hRi.integrableOn]
    simp only [setIntegral_univ, hσ]
  have hσm := hσi.aestronglyMeasurable
  have hplm : Measurable fun s : ℝ => Real.posLog (B₀ * s) := Real.continuous_posLog.measurable.comp (measurable_const.mul measurable_id)
  -- the estimate on the plane
  have key : Integrable (fun p : ℝ × ℝ => R p * (Real.posLog (σ p.1) + Real.posLog (B₀ * p.1))) (volume.prod volume) := by
    have hw : Integrable (fun p : ℝ × ℝ => σ p.1 * (1 + p.2 ^ 2)⁻¹) (volume.prod volume) := hσi.mul_prod integrable_inv_one_add_sq
    refine (((hRm.const_mul 3).add hw).add (hRi.const_mul (Real.posLog B₀))).mono' (hRi.aestronglyMeasurable.mul
      ((Real.continuous_posLog.comp_aestronglyMeasurable hσm).add hplm.aestronglyMeasurable).comp_fst) ?_
    filter_upwards [hR0, Measure.quasiMeasurePreserving_fst.ae hσ0] with p h0 h1
    rw [Real.norm_of_nonneg (mul_nonneg h0 (add_nonneg Real.posLog_nonneg Real.posLog_nonneg))]
    simp only [Pi.add_apply]
    set N : ℝ := ‖e2Equiv.symm p‖ with hN
    have n0 : |p.1| ≤ N := e2_abs_zero_le_norm (e2Equiv.symm p)
    have n1 : |p.2| ≤ N := e2_abs_one_le_norm (e2Equiv.symm p)
    have h2 := young_line h0 h1 p.2
    have h3 : R p * Real.log (1 + |p.2|) ≤ R p * Real.log (1 + N) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) h0
    have h4 : Real.posLog (B₀ * p.1) ≤ Real.posLog B₀ + Real.log (1 + N) := by
      refine Real.posLog_mul.trans (add_le_add_right ?_ _)
      rw [← Real.posLog_abs p.1]
      exact (Real.posLog_le_log_one_add (abs_nonneg _)).trans (Real.log_le_log (by positivity) (by linarith))
    have h5 := mul_le_mul_of_nonneg_left h4 h0
    have h6 : 0 ≤ R p * Real.posLog (R p) := mul_nonneg h0 Real.posLog_nonneg
    linarith
  have key2 : Integrable fun s => σ s * (Real.posLog (σ s) + Real.posLog (B₀ * s)) := by
    refine key.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
    simp only [integral_mul_const, hσ]
  -- back to the labels
  have hlast : Integrable fun s => B₀⁻¹ * σ s * (Real.posLog (B₀⁻¹ * σ s) + Real.posLog (B₀ * s)) := by
    have hm1 := hσm.const_mul B₀⁻¹
    refine ((key2.const_mul B₀⁻¹).add (hσi.const_mul (B₀⁻¹ * Real.posLog B₀⁻¹))).mono' (hm1.mul
      ((Real.continuous_posLog.comp_aestronglyMeasurable hm1).add hplm.aestronglyMeasurable)) ?_
    filter_upwards [hσ0] with s hs
    have hb : 0 ≤ B₀⁻¹ * σ s := mul_nonneg (inv_pos.2 hB₀).le hs
    rw [Real.norm_of_nonneg (mul_nonneg hb (add_nonneg Real.posLog_nonneg Real.posLog_nonneg))]
    simp only [Pi.add_apply]
    have h1 := mul_le_mul_of_nonneg_left (Real.posLog_mul (x := B₀⁻¹) (y := σ s)) hb
    linarith
  refine (integrable_comp_mul_left_iff (fun q => μ q * (Real.posLog (μ q) + Real.posLog q)) hB₀.ne').1 (hlast.congr ?_)
  filter_upwards [hσμ] with s hs
  simp only [hs, inv_mul_cancel_left₀ hB₀.ne']

theorem prove_filament_motion {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} {ρ ρ' : E2 → ℝ} {B B' X Y Z Z' : E2 → E2}
    (h : IsFilament B₀ μ ρ B X Y) (hZ : IsDeformation Z Z') (hρ : CarriesDensity Z ρ ρ') (hB : CarriesField Z B B')
    (hsq : MemLp (fun x => B' x - B₀ • ey) 2 volume) (h₀ : ∀ x, 0 ≤ ρ' x) (harea : volume {x | 0 < ρ' x} < ⊤)
    (hth : Integrable fun x => ρ' x * Real.log (ρ' x))
    (hgr : Integrable (fun p : E2 × E2 => ρ' p.1 * ρ' p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume)) :
    IsFilament B₀ μ ρ' B' (Z ∘ X) (Y ∘ Z') := by
  have hdef := deformation_comp_fil h.deformation hZ
  have hi : ∀ᵐ a, (fderiv ℝ Z a).det • ρ' (Z a) = ρ a := by
    filter_upwards [hZ.det_pos, hρ] with a h1 h2
    rw [h2, smul_eq_mul, mul_div_cancel₀ _ h1.ne']
  refine { deformation := hdef, field := ?_, field_sq := hsq, nonneg := h₀, integrable := ?_, load := ?_, area := harea, thermal := hth, gravity := hgr }
  · filter_upwards [fderiv_comp_ae_fil h.deformation hZ, h.field, (deformation_ae h.deformation).1 hB] with a h1 h2 h3
    rw [Function.comp_apply, h3, h2, h1, det_comp_fil, map_smul, smul_smul, mul_inv, ContinuousLinearMap.comp_apply]
  · rw [(deformation_integral hZ ρ').1]
    exact h.integrable.congr (hi.mono fun a ha => ha.symm)
  · intro p q hpq
    rw [← h.load p q hpq, ← integral_indicator (measurableSet_label hdef p q),
      ← integral_indicator (measurableSet_label h.deformation p q), (deformation_integral hZ _).2]
    refine integral_congr_ae ?_
    filter_upwards [hi] with a ha
    have e1 : lineLabel B₀ (Y ∘ Z') (Z a) = lineLabel B₀ Y a := by
      simp only [lineLabel, Function.comp_apply, hZ.left_inv a]
    by_cases hm : lineLabel B₀ Y a ∈ Icc p q
    · rw [indicator_of_mem (show Z a ∈ {x | lineLabel B₀ (Y ∘ Z') x ∈ Icc p q} by rw [mem_ofPred_eq, e1]; exact hm),
        indicator_of_mem (show a ∈ {x | lineLabel B₀ Y x ∈ Icc p q} from hm), ha]
    · rw [indicator_of_notMem (show Z a ∉ {x | lineLabel B₀ (Y ∘ Z') x ∈ Icc p q} by rw [mem_ofPred_eq, e1]; exact hm),
        indicator_of_notMem (show a ∉ {x | lineLabel B₀ Y x ∈ Icc p q} from hm), smul_zero]

end MagneticThreshold

end
