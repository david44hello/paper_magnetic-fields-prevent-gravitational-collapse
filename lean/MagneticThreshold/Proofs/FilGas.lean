/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilSqueeze
public import MagneticThreshold.Proofs.FilAdmissible

/-! # The gas of a squeezed bundle -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Classical

noncomputable section

namespace MagneticThreshold

/-! ### Basic geometry and measure on the plane -/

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

private lemma ae_ne_prod_e2 : ∀ᵐ p : E2 × E2 ∂(volume.prod volume), p.1 ≠ p.2 := by
  rw [ae_iff]
  have hset : {p : E2 × E2 | ¬p.1 ≠ p.2} = {p : E2 × E2 | p.1 = p.2} := by
    ext p; simp
  rw [hset]
  have hm : MeasurableSet {p : E2 × E2 | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hm]
  have hslice : ∀ x : E2, volume (Prod.mk x ⁻¹' {p : E2 × E2 | p.1 = p.2}) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' {p : E2 × E2 | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [this, measure_singleton]
  simp [hslice]

private lemma ae_coords_ne_zero_e2 : ∀ᵐ z : E2, z 0 ≠ 0 ∧ z 1 ≠ 0 := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 := by
    rw [ae_iff]
    have : {p : ℝ × ℝ | ¬p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext p; simp
    rw [this, Measure.prod_prod, measure_singleton, zero_mul]
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 := by
    rw [ae_iff]
    have : {p : ℝ × ℝ | ¬p.2 ≠ 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by ext p; simp
    rw [this, Measure.prod_prod, measure_singleton, mul_zero]
  exact e2Equiv_mp.quasiMeasurePreserving.ae (h1.and h2)

/-! ### Elementary inequalities and integrability helpers -/

private lemma enorm_eq_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖x‖ₑ = ENNReal.ofReal x := by
  rw [enorm_eq_nnnorm, ENNReal.ofReal]
  congr 1
  ext
  simp [Real.norm_of_nonneg hx, Real.coe_toNNReal x hx]

private lemma measurable_posLog : Measurable Real.posLog := by
  unfold Real.posLog
  exact measurable_const.max Real.measurable_log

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

private lemma abs_mul_log_le {t M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) (hM : 1 ≤ M) :
    |t * Real.log t| ≤ max 1 (M * Real.log M) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_mul, abs_zero]
    exact le_max_of_le_left zero_le_one
  · by_cases ht1 : t ≤ 1
    · have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht ht1
      have h1 : -Real.log t ≤ t⁻¹ := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
        rw [Real.log_inv] at this
        linarith
      have h2 : |t * Real.log t| = -(t * Real.log t) :=
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hlog_nonpos)
      have h3 : -(t * Real.log t) ≤ 1 := by
        calc -(t * Real.log t) = t * (-Real.log t) := by ring
          _ ≤ t * t⁻¹ := mul_le_mul_of_nonneg_left h1 ht
          _ = 1 := mul_inv_cancel₀ (ne_of_gt ht_pos)
      exact le_trans (by linarith) (le_max_left _ _)
    · push_neg at ht1
      have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht1)
      have hlog_le : Real.log t ≤ Real.log M := Real.log_le_log ht_pos htM
      rw [abs_of_nonneg (mul_nonneg ht hlog_nonneg)]
      exact le_trans (mul_le_mul htM hlog_le hlog_nonneg (by linarith)) (le_max_right _ _)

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
    push_neg at h
    rw [abs_of_nonneg (Real.log_nonneg h)]
    exact log_norm_sub_le x y

private lemma kNear_le_bound (z : E2) (hz0 : z 0 ≠ 0) (hz1 : z 1 ≠ 0) :
    kNear z ≤
      (if |z 0| < 1 then (√|z 0|)⁻¹ else 0) * (if |z 1| < 1 then (1 : ℝ) else 0) +
      (if |z 0| < 1 then (1 : ℝ) else 0) * (if |z 1| < 1 then (√|z 1|)⁻¹ else 0) := by
  unfold kNear
  by_cases h : ‖z‖ < 1
  · have h0 : |z 0| ≤ ‖z‖ := e2_abs_zero_le_norm z
    have h1 : |z 1| ≤ ‖z‖ := e2_abs_one_le_norm z
    have h0lt : |z 0| < 1 := lt_of_le_of_lt h0 h
    have h1lt : |z 1| < 1 := lt_of_le_of_lt h1 h
    have h0pos : 0 < |z 0| := abs_pos.mpr hz0
    have h1pos : 0 < |z 1| := abs_pos.mpr hz1
    have hprod : |z 0| * |z 1| ≤ ‖z‖ ^ 2 := by
      have hsq := e2_norm_sq z
      nlinarith [sq_nonneg (|z 0| - |z 1|), sq_abs (z 0), sq_abs (z 1)]
    have hlog_prod : Real.log |z 0| + Real.log |z 1| ≤ 2 * Real.log ‖z‖ := by
      rw [← Real.log_mul (ne_of_gt h0pos) (ne_of_gt h1pos)]
      have := Real.log_le_log (mul_pos h0pos h1pos) hprod
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hinv_sqrt : ∀ u : ℝ, 0 < u → -Real.log u ≤ 2 * (√u)⁻¹ := by
      intro u hu
      have hsu : 0 < √u := Real.sqrt_pos.mpr hu
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hsu)
      rw [Real.log_inv, Real.log_sqrt (le_of_lt hu)] at hle
      linarith
    have hlog_neg : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) (le_of_lt h)
    simp only [h, h0lt, h1lt, ↓reduceIte, mul_one, one_mul]
    rw [abs_of_nonpos hlog_neg]
    linarith [hinv_sqrt |z 0| h0pos, hinv_sqrt |z 1| h1pos]
  · simp only [h, ↓reduceIte]
    have hnn : ∀ t : ℝ, 0 ≤ if |t| < 1 then (√|t|)⁻¹ else 0 := fun t => by
      split_ifs <;> positivity
    have hnn1 : ∀ t : ℝ, 0 ≤ if |t| < 1 then (1 : ℝ) else 0 := fun t => by
      split_ifs <;> positivity
    exact add_nonneg (mul_nonneg (hnn (z 0)) (hnn1 (z 1))) (mul_nonneg (hnn1 (z 0)) (hnn (z 1)))

private lemma integrableOn_inv_sqrt_Ioo :
    IntegrableOn (fun t : ℝ => (√t)⁻¹) (Ioo 0 1) volume := by
  refine ⟨(Real.continuous_sqrt.measurable.inv).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_Ioo]
  let g : ℝ → ℝ≥0∞ := fun t => ‖(√t)⁻¹‖ₑ
  let u : ℕ → Set ℝ := fun n => Ioo (1 / ((n : ℝ) + 2)) 1
  have hu_sub : ∀ n, u n ⊆ Ioo (0 : ℝ) 1 := by
    intro n t ht
    refine ⟨lt_trans (by positivity) ht.1, ht.2⟩
  have hu_mono : Monotone u := by
    intro m n hmn t ht
    refine ⟨lt_of_le_of_lt ?_ ht.1, ht.2⟩
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    exact one_div_le_one_div_of_le hm hle
  have h_eq : (Ioo (0 : ℝ) 1).indicator g = fun t => ⨆ n : ℕ, (u n).indicator g t := by
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
        have hlt : 1 / ((n : ℝ) + 2) < t := by
          have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
          exact lt_of_le_of_lt (one_div_le_one_div_of_le h1 h2) hn
        have hmem : t ∈ u n := ⟨hlt, ht.2⟩
        calc g t = (u n).indicator g t := (indicator_of_mem hmem _).symm
          _ ≤ ⨆ k : ℕ, (u k).indicator g t := le_iSup (fun k => (u k).indicator g t) n
      · exact iSup_le fun k => indicator_le_self _ _ _
    · rw [indicator_of_notMem ht]
      symm
      rw [ENNReal.iSup_eq_zero]
      intro k
      exact indicator_of_notMem (fun h => ht (hu_sub k h)) _
  have h_meas : ∀ n : ℕ, Measurable ((u n).indicator g) := fun n =>
    (Real.continuous_sqrt.measurable.inv.enorm).indicator measurableSet_Ioo
  have h_mono_fn : Monotone (fun n : ℕ => (u n).indicator g) := fun m n hmn t =>
    indicator_le_indicator_of_subset (hu_mono hmn) (fun _ => zero_le) t
  have h_step : ∀ n : ℕ, ∫⁻ t, (u n).indicator g t ≤ ENNReal.ofReal 2 := by
    intro n
    let a : ℝ := 1 / ((n : ℝ) + 2)
    have ha_pos : 0 < a := by positivity
    have ha_lt : a < 1 := by
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_lt_one (by positivity)).mpr this
    have hcont : ContinuousOn (fun t : ℝ => (√t)⁻¹) (Icc a 1) :=
      Real.continuous_sqrt.continuousOn.inv₀ fun t ht =>
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos ht.1))
    have hint_un : IntegrableOn (fun t : ℝ => (√t)⁻¹) (u n) volume :=
      hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_iv : IntervalIntegrable (fun t : ℝ => (√t)⁻¹) volume a 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ha_lt)).mpr
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hderiv : ∀ t ∈ uIcc a 1, HasDerivAt (fun s => 2 * √s) (√t)⁻¹ t := by
      intro t ht
      rw [uIcc_of_le (le_of_lt ha_lt)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      have hd := (Real.hasDerivAt_sqrt (ne_of_gt ht_pos)).const_mul 2
      convert hd using 1
      have hsp : √t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
      field_simp [hsp]
    have hftc : ∫ t in a..1, (√t)⁻¹ = 2 * √1 - 2 * √a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv
    have hint_le : ∫ t in u n, (√t)⁻¹ ≤ 2 := by
      have heq : ∫ t in u n, (√t)⁻¹ = ∫ t in a..1, (√t)⁻¹ := by
        rw [intervalIntegral.integral_of_le (le_of_lt ha_lt), integral_Ioc_eq_integral_Ioo]
      rw [heq, hftc, Real.sqrt_one]
      linarith [Real.sqrt_nonneg a]
    have hlin_eq : ∫⁻ t, (u n).indicator g t = ENNReal.ofReal (∫ t in u n, (√t)⁻¹) := by
      rw [lintegral_indicator measurableSet_Ioo]
      have hg_eq : ∀ t, g t = ENNReal.ofReal (√t)⁻¹ := fun t =>
        enorm_eq_ofReal_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t))
      simp_rw [hg_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hint_un
        (Eventually.of_forall fun t => inv_nonneg.mpr (Real.sqrt_nonneg t))).symm
    rw [hlin_eq]
    exact ENNReal.ofReal_le_ofReal hint_le
  change ∫⁻ t, (Ioo (0 : ℝ) 1).indicator g t < ⊤
  rw [h_eq, lintegral_iSup h_meas h_mono_fn]
  exact lt_of_le_of_lt (iSup_le h_step) ENNReal.ofReal_lt_top

private lemma integrable_inv_sqrt_abs_lt_one :
    Integrable (fun t : ℝ => if |t| < 1 then (√|t|)⁻¹ else 0) volume := by
  let g₁ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (fun s => (√s)⁻¹)
  have hg₁ : Integrable g₁ volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr integrableOn_inv_sqrt_Ioo
  have hg₂ : Integrable (fun t : ℝ => g₁ (-t)) volume := hg₁.comp_neg
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]
    have : {t : ℝ | ¬t ≠ 0} = {0} := by ext t; simp
    rw [this, measure_singleton]
  refine (hg₁.add hg₂).congr ?_
  filter_upwards [hne] with t ht
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have h1 : t ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.1]
    have h2 : |t| = -t := abs_of_neg ht_neg
    simp only [Pi.add_apply, g₁, indicator_of_notMem h1, zero_add, h2]
    by_cases hlt : -t < 1
    · have hmem : -t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hlt⟩
      simp [hlt, indicator_of_mem hmem]
    · have hmem : -t ∉ Ioo (0 : ℝ) 1 := fun h => hlt h.2
      simp [hlt, indicator_of_notMem hmem]
  · have h1 : -t ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.1]
    have h2 : |t| = t := abs_of_pos ht_pos
    simp only [Pi.add_apply, g₁, indicator_of_notMem h1, add_zero, h2]
    by_cases hlt : t < 1
    · have hmem : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, hlt⟩
      simp [hlt, indicator_of_mem hmem]
    · have hmem : t ∉ Ioo (0 : ℝ) 1 := fun h => hlt h.2
      simp [hlt, indicator_of_notMem hmem]

private lemma integrable_kNear : Integrable kNear volume := by
  let f₀ : ℝ → ℝ := fun t => if |t| < 1 then (1 : ℝ) else 0
  let f₁ : ℝ → ℝ := fun t => if |t| < 1 then (√|t|)⁻¹ else 0
  have hf₀ : Integrable f₀ volume := by
    have heq : f₀ = (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
      funext t
      simp [f₀, indicator_apply, abs_lt]
    rw [heq, integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hf₁ : Integrable f₁ volume := integrable_inv_sqrt_abs_lt_one
  have hprod : Integrable (fun p : ℝ × ℝ => f₁ p.1 * f₀ p.2 + f₀ p.1 * f₁ p.2)
      (volume.prod volume) := (hf₁.mul_prod hf₀).add (hf₀.mul_prod hf₁)
  have hbound : Integrable (fun z : E2 => f₁ (z 0) * f₀ (z 1) + f₀ (z 0) * f₁ (z 1)) volume :=
    (e2Equiv_mp.integrable_comp_emb e2Equiv.measurableEmbedding).mpr hprod
  refine hbound.mono' kNear_measurable.aestronglyMeasurable ?_
  filter_upwards [ae_coords_ne_zero_e2] with z ⟨hz0, hz1⟩
  rw [Real.norm_of_nonneg (kNear_nonneg z)]
  exact kNear_le_bound z hz0 hz1

private lemma integrable_mul_kNear {ρ : E2 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρ_int : Integrable ρ) {M : ℝ} (hM : ∀ x, ρ x ≤ M) :
    Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * kNear (p.1 - p.2)) (volume.prod volume) := by
  let M' : ℝ := max M 0
  have hM'₀ : 0 ≤ M' := le_max_right _ _
  have hρM' : ∀ x, ρ x ≤ M' := fun x => le_trans (hM x) (le_max_left _ _)
  have hdom_meas : Measurable (fun p : E2 × E2 => ρ p.1 * (M' * kNear (p.1 - p.2))) :=
    (hρm.comp measurable_fst).mul
      (measurable_const.mul (kNear_measurable.comp (measurable_fst.sub measurable_snd)))
  have hdom_int : Integrable (fun p : E2 × E2 => ρ p.1 * (M' * kNear (p.1 - p.2)))
      (volume.prod volume) := by
    rw [integrable_prod_iff hdom_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact ((integrable_kNear.comp_sub_left x).const_mul M').const_mul (ρ x)
    · have hnorm_eq : ∀ x : E2, ∫ y : E2, ‖ρ x * (M' * kNear (x - y))‖ =
          ρ x * (M' * ∫ z : E2, kNear z) := by
        intro x
        have hnn : ∀ y : E2, ‖ρ x * (M' * kNear (x - y))‖ = ρ x * (M' * kNear (x - y)) := fun y =>
          Real.norm_of_nonneg (mul_nonneg (hρ₀ x) (mul_nonneg hM'₀ (kNear_nonneg _)))
        simp_rw [hnn, integral_const_mul, integral_sub_left_eq_self]
      simp_rw [hnorm_eq]
      exact hρ_int.mul_const _
  have hf_meas : Measurable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * kNear (p.1 - p.2)) :=
    ((hρm.comp measurable_fst).mul (hρm.comp measurable_snd)).mul
      (kNear_measurable.comp (measurable_fst.sub measurable_snd))
  refine hdom_int.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hρ₀ p.1) (hρ₀ p.2)) (kNear_nonneg _))]
  calc ρ p.1 * ρ p.2 * kNear (p.1 - p.2)
      = ρ p.1 * (ρ p.2 * kNear (p.1 - p.2)) := by ring
    _ ≤ ρ p.1 * (M' * kNear (p.1 - p.2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hρM' p.2) (kNear_nonneg _)) (hρ₀ p.1)

/-! ### Step 0: position of the lines of `T` and bound on `B₂` in the layer -/

private lemma lineLabel_filMap {B₀ L m r : ℝ} (hB₀ : B₀ ≠ 0) (χ : ℝ → ℝ) (x : E2) :
    lineLabel B₀ (filMap B₀ L m r χ) x = m + filPsi B₀ L r χ x := by
  simp [lineLabel, filMap, mul_div_cancel₀ _ hB₀]

private lemma filHeight_bounds {r : ℝ} (hr : 0 < r) {x : E2} (hx : |x 1| ≤ r) :
    2 * r ≤ filHeight r x ∧ filHeight r x ≤ 3 * r := by
  unfold filHeight
  have h1 : r ≤ √(x 1 ^ 2 + r ^ 2) := by
    calc r = √(r ^ 2) := (Real.sqrt_sq (le_of_lt hr)).symm
      _ ≤ √(x 1 ^ 2 + r ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 1)])
  have h2 : √(x 1 ^ 2 + r ^ 2) ≤ 2 * r := by
    have hsq : x 1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]
    calc √(x 1 ^ 2 + r ^ 2)
        ≤ √((2 * r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * r := Real.sqrt_sq (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_e2_first (c s : ℝ) :
    HasDerivAt (fun t : ℝ => (!₂[t, c] : E2)) (EuclideanSpace.single 0 1) s := by
  have heq : (fun t : ℝ => (!₂[t, c] : E2)) =
      (fun t : ℝ => !₂[0, c] + t • EuclideanSpace.single 0 1) := by
    funext t
    simp [e2_mk_eq_add_smul, add_comm]
  rw [heq]
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add !₂[0, c]

private lemma filPsi_inj_first {B₀ L r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r)
    {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {x y : E2}
    (h1 : x 1 = y 1) (hψ : filPsi B₀ L r χ x = filPsi B₀ L r χ y) : x = y := by
  obtain ⟨hψ_smooth, hψ_pos, _⟩ := filPsi_facts hB₀ hL hr hχ
  let g : ℝ → ℝ := fun s => filPsi B₀ L r χ !₂[s, x 1]
  let g' : ℝ → ℝ := fun s => fderiv ℝ (filPsi B₀ L r χ) !₂[s, x 1] (EuclideanSpace.single 0 1)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hd := ((hψ_smooth.differentiable (by simp)) !₂[s, x 1]).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_e2_first (x 1) s)
    simpa [g, g', Function.comp_def] using hd
  have hx_eq : !₂[x 0, x 1] = x := by ext i; fin_cases i <;> simp
  have hy_eq : !₂[y 0, x 1] = y := by ext i; fin_cases i <;> simp [h1]
  have hgeq : g (x 0) = g (y 0) := by simp [g, hx_eq, hy_eq, hψ]
  have hx0 : x 0 = y 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ => hg_deriv s)
      have hpos : 0 < g' c := hψ_pos !₂[c, x 1]
      rw [hgeq, sub_self, zero_div] at hc
      linarith
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ => hg_deriv s)
      have hpos : 0 < g' c := hψ_pos !₂[c, x 1]
      rw [hgeq, sub_self, zero_div] at hc
      linarith
  ext i
  fin_cases i
  · exact hx0
  · exact h1

private lemma filField_snd_eq_of_norm_lt {B₀ L r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r)
    {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {x : E2}
    (hx : ‖x‖ < 2 * (L / (2 * B₀))) :
    filField B₀ L r χ x 1 =
      L / Real.pi * ((1 + (x 0 / filHeight r x) ^ 2)⁻¹ * (1 / filHeight r x)) := by
  obtain ⟨hψ_smooth, _, _⟩ := filPsi_facts hB₀ hL hr hχ
  let δ : ℝ := L / (2 * B₀)
  let t : ℝ := filHeight r x
  let γ : ℝ → E2 := fun s => !₂[s, x 1]
  let g : ℝ → ℝ := fun s => filPsi B₀ L r χ (γ s)
  let g₂ : ℝ → ℝ := fun s => L / Real.pi * Real.arctan (s / t)
  have hγ_x : γ (x 0) = x := by ext i; fin_cases i <;> simp [γ]
  have hγ_cont : Continuous γ := by
    have heq : γ = fun s : ℝ => !₂[0, x 1] + s • EuclideanSpace.single 0 1 := by
      funext s; simp [γ, e2_mk_eq_add_smul, add_comm]
    rw [heq]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hg1 : HasDerivAt g (fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 0 1)) (x 0) := by
    have hd := ((hψ_smooth.differentiable (by simp)) (γ (x 0))).hasFDerivAt.comp_hasDerivAt (x 0)
      (hasDerivAt_e2_first (x 1) (x 0))
    rwa [hγ_x] at hd
  have h_ev : g =ᶠ[𝓝 (x 0)] g₂ := by
    have hopen : IsOpen (γ ⁻¹' Metric.ball (0 : E2) (2 * δ)) :=
      Metric.isOpen_ball.preimage hγ_cont
    have hmem : x 0 ∈ γ ⁻¹' Metric.ball (0 : E2) (2 * δ) := by
      simp [Metric.mem_ball, hγ_x, δ, hx]
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have hsnorm : ‖γ s‖ < 2 * δ := by simpa [Metric.mem_ball] using hs
    have hsq : ‖γ s‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      nlinarith [norm_nonneg (γ s)]
    have hχ0 : χ (‖γ s‖ ^ 2) = 0 := hχ.zero _ hsq
    have ht_eq : filHeight r (γ s) = t := by simp [t, filHeight, γ]
    simp [g, g₂, filPsi, hχ0, ht_eq, γ]
  have hg2 : HasDerivAt g₂ (L / Real.pi * ((1 + (x 0 / t) ^ 2)⁻¹ * (1 / t))) (x 0) := by
    have hdiv : HasDerivAt (fun s : ℝ => s / t) (1 / t) (x 0) :=
      (hasDerivAt_id (x 0)).div_const t
    have harc : HasDerivAt (fun s : ℝ => Real.arctan (s / t))
        ((1 + (x 0 / t) ^ 2)⁻¹ * (1 / t)) (x 0) := by
      have hd := (Real.hasDerivAt_arctan (x 0 / t)).comp (x 0) hdiv
      simpa [Function.comp_def] using hd
    exact harc.const_mul (L / Real.pi)
  have heq_deriv := hg1.unique (hg2.congr_of_eventuallyEq h_ev)
  simpa [filField, t] using heq_deriv

private lemma fil_layer_pos_and_field {B₀ L m r σ : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r)
    (hσ₀ : 0 < σ) (hσ₁ : σ < 1) {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ)
    (hrC : (3 * Real.tan ((1 - σ) * Real.pi / 2) + 1) * r < L / (2 * B₀))
    {x : E2} (hx1 : |x 1| < r)
    (hlabel : |lineLabel B₀ (filMap B₀ L m r χ) x - m| ≤ (1 - σ) * (L / 2)) :
    ‖x‖ ≤ (3 * Real.tan ((1 - σ) * Real.pi / 2) + 1) * r ∧
      filField B₀ L r χ x 1 ≤ L / (2 * Real.pi * r) := by
  let δ : ℝ := L / (2 * B₀)
  let α : ℝ := (1 - σ) * Real.pi / 2
  let c' : ℝ := Real.tan α
  let t : ℝ := filHeight r x
  have hδ : 0 < δ := by positivity
  have hα_pos : 0 < α := by
    have : 0 < 1 - σ := by linarith
    positivity
  have hα_lt : α < Real.pi / 2 := by
    dsimp only [α]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hc'_nonneg : 0 ≤ c' := by
    have h0 : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hα_mem : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hα_lt⟩
    simpa [c', Real.tan_zero] using Real.strictMonoOn_tan.monotoneOn h0 hα_mem (le_of_lt hα_pos)
  obtain ⟨ht_lo, ht_hi⟩ := filHeight_bounds hr (le_of_lt hx1)
  have ht_pos : 0 < t := by linarith
  let q : ℝ := lineLabel B₀ (filMap B₀ L m r χ) x
  have hq : q = m + filPsi B₀ L r χ x := lineLabel_filMap (ne_of_gt hB₀) χ x
  let θ : ℝ := (q - m) * Real.pi / L
  have hθ_abs : |θ| ≤ α := by
    have hpi : 0 < Real.pi := Real.pi_pos
    calc |θ| = |q - m| * Real.pi / L := by
          simp [θ, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]
      _ ≤ (1 - σ) * (L / 2) * Real.pi / L := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlabel (le_of_lt hpi)) (le_of_lt hL)
      _ = α := by dsimp only [α]; field_simp [ne_of_gt hL]
  have hθ_mem : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hab := abs_le.mp hθ_abs
    exact ⟨by linarith, by linarith⟩
  have htan_le : |Real.tan θ| ≤ c' := by
    have hab := abs_le.mp hθ_abs
    have hα_mem : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hα_lt⟩
    have hmα_mem : -α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have h_hi : Real.tan θ ≤ c' := Real.strictMonoOn_tan.monotoneOn hθ_mem hα_mem hab.2
    have h_lo : -c' ≤ Real.tan θ := by
      rw [← Real.tan_neg]
      exact Real.strictMonoOn_tan.monotoneOn hmα_mem hθ_mem hab.1
    exact abs_le.mpr ⟨h_lo, h_hi⟩
  let x₁s : ℝ := t * Real.tan θ
  let xs : E2 := !₂[x₁s, x 1]
  have hx₁s_abs : |x₁s| ≤ 3 * c' * r := by
    rw [abs_mul, abs_of_pos ht_pos]
    calc t * |Real.tan θ| ≤ (3 * r) * c' :=
          mul_le_mul ht_hi htan_le (abs_nonneg _) (by linarith)
      _ = 3 * c' * r := by ring
  have hxs_norm : ‖xs‖ ≤ (3 * c' + 1) * r := by
    have h1 := e2_norm_le_abs_add_abs xs
    have hxs0 : xs 0 = x₁s := by simp [xs]
    have hxs1 : xs 1 = x 1 := by simp [xs]
    rw [hxs0, hxs1] at h1
    linarith
  have hxs_lt : ‖xs‖ < 2 * δ := by
    have : (3 * c' + 1) * r < δ := hrC
    linarith
  have hxs_χ : χ (‖xs‖ ^ 2) = 0 :=
    hχ.zero _ (by nlinarith [norm_nonneg xs])
  have hxs_psi : filPsi B₀ L r χ xs = filPsi B₀ L r χ x := by
    have hht : filHeight r xs = t := by simp [t, filHeight, xs]
    have hxs0 : xs 0 = x₁s := by simp [xs]
    have hdiv : x₁s / t = Real.tan θ := by
      simp [x₁s, mul_div_cancel_left₀ _ (ne_of_gt ht_pos)]
    calc filPsi B₀ L r χ xs
        = L / Real.pi * Real.arctan (x₁s / t) := by simp [filPsi, hxs_χ, hht, hxs0]
      _ = L / Real.pi * Real.arctan (Real.tan θ) := by rw [hdiv]
      _ = L / Real.pi * θ := by rw [Real.arctan_tan hθ_mem.1 hθ_mem.2]
      _ = q - m := by
          simp only [θ]
          field_simp [ne_of_gt hL, ne_of_gt Real.pi_pos]
      _ = filPsi B₀ L r χ x := by linarith [hq]
  have hxxs : x = xs := filPsi_inj_first hB₀ hL hr hχ (by simp [xs]) hxs_psi.symm
  have hx_norm : ‖x‖ ≤ (3 * c' + 1) * r := hxxs ▸ hxs_norm
  have hx_lt : ‖x‖ < 2 * δ := hxxs ▸ hxs_lt
  refine ⟨hx_norm, ?_⟩
  rw [filField_snd_eq_of_norm_lt hB₀ hL hr hχ hx_lt]
  have hinv1 : (1 + (x 0 / t) ^ 2)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x 0 / t)])
  have hinv2 : 1 / t ≤ 1 / (2 * r) :=
    one_div_le_one_div_of_le (by positivity) ht_lo
  have hprod_le : (1 + (x 0 / t) ^ 2)⁻¹ * (1 / t) ≤ 1 * (1 / (2 * r)) :=
    mul_le_mul hinv1 hinv2 (by positivity) zero_le_one
  calc L / Real.pi * ((1 + (x 0 / t) ^ 2)⁻¹ * (1 / t))
      ≤ L / Real.pi * (1 * (1 / (2 * r))) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = L / (2 * Real.pi * r) := by ring

/-! ### Step 1: outer gas `ρ_out` and inner gas `ρ_in` -/

private def rhoOut (B₀ L m : ℝ) (μ : ℝ → ℝ) (T : Set ℝ) (x : E2) : ℝ :=
  if m + B₀ * x 0 ∉ T ∧ x 1 ∈ Ioc (3 * (L / (2 * B₀))) (3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * x 0))
  then 1 else 0

private lemma rhoOut_nonneg (B₀ L m : ℝ) (μ : ℝ → ℝ) (T : Set ℝ) (x : E2) :
    0 ≤ rhoOut B₀ L m μ T x := by
  unfold rhoOut; split_ifs <;> norm_num

private lemma rhoOut_le_one (B₀ L m : ℝ) (μ : ℝ → ℝ) (T : Set ℝ) (x : E2) :
    rhoOut B₀ L m μ T x ≤ 1 := by
  unfold rhoOut; split_ifs <;> norm_num

private lemma rhoOut_mul_log_eq_zero (B₀ L m : ℝ) (μ : ℝ → ℝ) (T : Set ℝ) (x : E2) :
    rhoOut B₀ L m μ T x * Real.log (rhoOut B₀ L m μ T x) = 0 := by
  unfold rhoOut; split_ifs <;> simp

private lemma rhoOut_measurable (B₀ L m : ℝ) {μ : ℝ → ℝ} (hμm : Measurable μ)
    {T : Set ℝ} (hT : MeasurableSet T) :
    Measurable (rhoOut B₀ L m μ T) := by
  have hx0 : Measurable (fun x : E2 => x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).measurable
  have hx1 : Measurable (fun x : E2 => x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable
  have hq : Measurable (fun x : E2 => m + B₀ * x 0) :=
    measurable_const.add (measurable_const.mul hx0)
  have hs1 : MeasurableSet {x : E2 | m + B₀ * x 0 ∉ T} := hT.compl.preimage hq
  have hs2 : MeasurableSet {x : E2 | 3 * (L / (2 * B₀)) < x 1} :=
    measurableSet_lt measurable_const hx1
  have hs3 : MeasurableSet {x : E2 | x 1 ≤ 3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * x 0)} :=
    measurableSet_le hx1 (measurable_const.add (measurable_const.mul (hμm.comp hq)))
  have hset : MeasurableSet {x : E2 | m + B₀ * x 0 ∉ T ∧
      x 1 ∈ Ioc (3 * (L / (2 * B₀))) (3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * x 0))} := by
    have : {x : E2 | m + B₀ * x 0 ∉ T ∧
        x 1 ∈ Ioc (3 * (L / (2 * B₀))) (3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * x 0))} =
        {x : E2 | m + B₀ * x 0 ∉ T} ∩ ({x : E2 | 3 * (L / (2 * B₀)) < x 1} ∩
          {x : E2 | x 1 ≤ 3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * x 0)}) := by
      ext x; simp [Ioc, and_assoc]
    rw [this]
    exact hs1.inter (hs2.inter hs3)
  exact Measurable.ite hset measurable_const measurable_const

private lemma rhoOut_mul_integral {B₀ : ℝ} (L m : ℝ) (hB₀ : 0 < B₀) {μ : ℝ → ℝ}
    (hμ₀ : ∀ q, 0 ≤ μ q) (hμm : Measurable μ) {T : Set ℝ} (hT : MeasurableSet T)
    {h : ℝ → ℝ} (hhm : Measurable h) (hh₀ : ∀ q, 0 ≤ h q)
    (hμh : Integrable (fun q => μ q * h q)) :
    Integrable (fun x : E2 => rhoOut B₀ L m μ T x * h (m + B₀ * x 0)) ∧
      ∫ x : E2, rhoOut B₀ L m μ T x * h (m + B₀ * x 0) = ∫ q in Tᶜ, μ q * h q := by
  let H : ℝ := 3 * (L / (2 * B₀))
  let F : ℝ × ℝ → ℝ := fun p => rhoOut B₀ L m μ T !₂[p.1, p.2] * h (m + B₀ * p.1)
  have hF_meas : Measurable F :=
    ((rhoOut_measurable B₀ L m hμm hT).comp e2Equiv.symm.measurable).mul
      (hhm.comp (measurable_const.add (measurable_const.mul measurable_fst)))
  have hF_nonneg : ∀ p, 0 ≤ F p := fun p =>
    mul_nonneg (rhoOut_nonneg B₀ L m μ T _) (hh₀ _)
  have h_inner : ∀ x₀ : ℝ, Integrable (fun x₁ : ℝ => F (x₀, x₁)) volume ∧
      ∫ x₁ : ℝ, F (x₀, x₁) = Tᶜ.indicator (fun q => B₀ * (μ q * h q)) (m + B₀ * x₀) := by
    intro x₀
    let q : ℝ := m + B₀ * x₀
    by_cases hqT : q ∈ T
    · have hzero : (fun x₁ : ℝ => F (x₀, x₁)) = fun _ => 0 := by
        funext x₁; simp [F, rhoOut, q, hqT]
      rw [hzero]
      exact ⟨integrable_zero _ _ _, by simp [indicator_of_notMem, q, hqT]⟩
    · have hind : (fun x₁ : ℝ => F (x₀, x₁)) =
          (Ioc H (H + B₀ * μ q)).indicator (fun _ => h q) := by
        funext x₁
        by_cases hx₁ : x₁ ∈ Ioc H (H + B₀ * μ q)
        · have hcond : m + B₀ * (!₂[x₀, x₁] : E2) 0 ∉ T ∧
              (!₂[x₀, x₁] : E2) 1 ∈ Ioc (3 * (L / (2 * B₀)))
                (3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * (!₂[x₀, x₁] : E2) 0)) := by
            refine ⟨?_, ?_⟩
            · simpa [q] using hqT
            · simpa [H, q] using hx₁
          simp only [F, rhoOut, if_pos hcond, one_mul, indicator_of_mem hx₁]
          rfl
        · have hcond : ¬(m + B₀ * (!₂[x₀, x₁] : E2) 0 ∉ T ∧
              (!₂[x₀, x₁] : E2) 1 ∈ Ioc (3 * (L / (2 * B₀)))
                (3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * (!₂[x₀, x₁] : E2) 0))) := by
            intro ⟨_, h2⟩
            exact hx₁ (by simpa [H, q] using h2)
          simp only [F, rhoOut, if_neg hcond, zero_mul, indicator_of_notMem hx₁]
      rw [hind]
      refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
        (integrableOn_const (by simp [Real.volume_Ioc])), ?_⟩
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by nlinarith [hμ₀ q]),
        indicator_of_mem (show q ∈ Tᶜ from hqT)]
      ring
  let g : ℝ → ℝ := Tᶜ.indicator (fun q => B₀ * (μ q * h q))
  have hg_int : Integrable g volume := (hμh.const_mul B₀).indicator hT.compl
  have hg_comp_int : Integrable (fun x₀ : ℝ => g (m + B₀ * x₀)) volume :=
    (hg_int.comp_add_left m).comp_mul_left' (ne_of_gt hB₀)
  have hF_int : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x₀ => (h_inner x₀).1, ?_⟩
    have hnorm : (fun x₀ => ∫ x₁, ‖F (x₀, x₁)‖) = fun x₀ => g (m + B₀ * x₀) := by
      funext x₀
      simp_rw [fun x₁ => Real.norm_of_nonneg (hF_nonneg (x₀, x₁))]
      exact (h_inner x₀).2
    rw [hnorm]
    exact hg_comp_int
  have hF_int_val : ∫ p : ℝ × ℝ, F p ∂(volume.prod volume) = ∫ q in Tᶜ, μ q * h q := by
    rw [integral_prod F hF_int]
    simp_rw [fun x₀ => (h_inner x₀).2]
    change ∫ x₀ : ℝ, g (m + B₀ * x₀) = _
    have hsub : ∫ x₀ : ℝ, g (m + B₀ * x₀) = |B₀⁻¹| • ∫ y : ℝ, g (m + y) :=
      Measure.integral_comp_mul_left (fun y => g (m + y)) B₀
    rw [hsub, integral_add_left_eq_self g m, smul_eq_mul, abs_of_pos (inv_pos.mpr hB₀)]
    simp only [g]
    rw [integral_indicator hT.compl, integral_const_mul, inv_mul_cancel_left₀ (ne_of_gt hB₀)]
  have hcomp_eq : (fun p : ℝ × ℝ => rhoOut B₀ L m μ T (e2Equiv.symm p) *
      h (m + B₀ * (e2Equiv.symm p) 0)) = F := by
    funext ⟨x₀, x₁⟩
    simp [F, e2Equiv]
  have h_e2_int : Integrable (fun x : E2 => rhoOut B₀ L m μ T x * h (m + B₀ * x 0)) volume := by
    rw [← e2Equiv_mp.symm.integrable_comp_emb e2Equiv.symm.measurableEmbedding]
    change Integrable (fun p : ℝ × ℝ => rhoOut B₀ L m μ T (e2Equiv.symm p) *
      h (m + B₀ * (e2Equiv.symm p) 0)) (volume.prod volume)
    rwa [hcomp_eq]
  have h_e2_val : ∫ x : E2, rhoOut B₀ L m μ T x * h (m + B₀ * x 0) = ∫ q in Tᶜ, μ q * h q := by
    rw [← e2Equiv_mp.symm.integral_comp' (g := fun x : E2 => rhoOut B₀ L m μ T x * h (m + B₀ * x 0))]
    simp_rw [show ∀ p : ℝ × ℝ, rhoOut B₀ L m μ T (e2Equiv.symm p) *
      h (m + B₀ * (e2Equiv.symm p) 0) = F p from fun p => congr_fun hcomp_eq p]
    exact hF_int_val
  exact ⟨h_e2_int, h_e2_val⟩

private lemma rhoOut_integrable_and_area {B₀ L m : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ}
    (hμ₀ : ∀ q, 0 ≤ μ q) (hμm : Measurable μ) (hμ : Integrable μ)
    {T : Set ℝ} (hT : MeasurableSet T) :
    Integrable (rhoOut B₀ L m μ T) ∧
      ∫ x : E2, rhoOut B₀ L m μ T x = ∫ q in Tᶜ, μ q ∧
      volume {x : E2 | 0 < rhoOut B₀ L m μ T x} < ⊤ := by
  have h1 := rhoOut_mul_integral L m hB₀ hμ₀ hμm hT measurable_const
    (fun _ => zero_le_one) (by simpa using hμ)
  simp only [mul_one] at h1
  refine ⟨h1.1, h1.2, ?_⟩
  let A : Set E2 := {x | 0 < rhoOut B₀ L m μ T x}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (rhoOut_measurable B₀ L m hμm hT)
  have hind : rhoOut B₀ L m μ T = A.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases h : m + B₀ * x 0 ∉ T ∧
        x 1 ∈ Ioc (3 * (L / (2 * B₀))) (3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * x 0))
    · have hval : rhoOut B₀ L m μ T x = 1 := by simp only [rhoOut, if_pos h]
      have hmem : x ∈ A := by simp only [A, mem_setOf_eq, hval]; exact zero_lt_one
      rw [hval, indicator_of_mem hmem]
    · have hval : rhoOut B₀ L m μ T x = 0 := by simp only [rhoOut, if_neg h]
      have hnot : x ∉ A := by simp only [A, mem_setOf_eq, hval]; exact lt_irrefl 0
      rw [hval, indicator_of_notMem hnot]
  have hint_on : IntegrableOn (fun _ : E2 => (1 : ℝ)) A volume := by
    rw [← integrable_indicator_iff hA_meas, ← hind]
    exact h1.1
  have h2 : ∫⁻ _ : E2, ‖(1 : ℝ)‖ₑ ∂(volume.restrict A) < ⊤ := hint_on.2
  have h1eq : (‖(1 : ℝ)‖ₑ : ℝ≥0∞) = 1 := by
    rw [enorm_eq_ofReal_of_nonneg zero_le_one, ENNReal.ofReal_one]
  simp_rw [h1eq] at h2
  rw [lintegral_const, one_mul, Measure.restrict_apply_univ] at h2
  exact h2

private lemma rhoOut_log_integrable {B₀ L m : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) {μ : ℝ → ℝ}
    (hμ₀ : ∀ q, 0 ≤ μ q) (hμm : Measurable μ) (hμ : Integrable μ) (hadm : IsAdmissibleLoad μ)
    {T : Set ℝ} (hT : MeasurableSet T) :
    Integrable (fun x : E2 => rhoOut B₀ L m μ T x * Real.log (1 + ‖x‖)) := by
  let H : ℝ := 3 * (L / (2 * B₀))
  have hH : 0 < H := by positivity
  let A : ℝ := max 1 (max (1 + |m| / B₀ + H) (max B₀⁻¹ B₀))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_c : 1 + |m| / B₀ + H ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hA_inv : B₀⁻¹ ≤ A := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hA_B : B₀ ≤ A := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hlog3A_nonneg : 0 ≤ Real.log (3 * A) := Real.log_nonneg (by linarith)
  let h : ℝ → ℝ := fun q => Real.log (3 * A) + Real.posLog (μ q) + Real.posLog q
  have hhm : Measurable h :=
    (measurable_const.add (measurable_posLog.comp hμm)).add measurable_posLog
  have hh₀ : ∀ q, 0 ≤ h q := fun q => by
    have h1 : 0 ≤ Real.posLog (μ q) := by simp [Real.posLog]
    have h2 : 0 ≤ Real.posLog q := by simp [Real.posLog]
    linarith
  have hμh : Integrable (fun q => μ q * h q) := by
    have heq : (fun q => μ q * h q) =
        fun q => Real.log (3 * A) * μ q + μ q * (Real.posLog (μ q) + Real.posLog q) := by
      funext q; simp only [h]; ring
    rw [heq]
    exact (hμ.const_mul (Real.log (3 * A))).add hadm
  have hdom := (rhoOut_mul_integral L m hB₀ hμ₀ hμm hT hhm hh₀ hμh).1
  have hf_meas : Measurable (fun x : E2 => rhoOut B₀ L m μ T x * Real.log (1 + ‖x‖)) :=
    (rhoOut_measurable B₀ L m hμm hT).mul
      (Real.measurable_log.comp (measurable_const.add continuous_norm.measurable))
  refine hdom.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
  rw [Real.norm_of_nonneg (mul_nonneg (rhoOut_nonneg B₀ L m μ T x) hlog_nonneg)]
  by_cases hsupp : rhoOut B₀ L m μ T x = 0
  · simp [hsupp]
  · have hcond : m + B₀ * x 0 ∉ T ∧ x 1 ∈ Ioc H (H + B₀ * μ (m + B₀ * x 0)) := by
      unfold rhoOut at hsupp
      by_contra hc
      dsimp only [H] at hc
      exact hsupp (if_neg hc)
    let q : ℝ := m + B₀ * x 0
    have hx0_abs : |x 0| ≤ (|q| + |m|) / B₀ := by
      have hx0_eq : x 0 = (q - m) / B₀ := by
        simp only [q]; field_simp [ne_of_gt hB₀]; ring
      rw [hx0_eq, abs_div, abs_of_pos hB₀]
      exact div_le_div_of_nonneg_right (abs_sub q m) (le_of_lt hB₀)
    have hx1_abs : |x 1| ≤ H + B₀ * μ q := by
      rw [abs_of_pos (lt_trans hH hcond.2.1)]
      exact hcond.2.2
    have hnorm_le : 1 + ‖x‖ ≤ (3 * A) * max 1 (max |q| (μ q)) := by
      have h1 := e2_norm_le_abs_add_abs x
      have hdiv : (|q| + |m|) / B₀ = B₀⁻¹ * |q| + |m| / B₀ := by ring
      have hm1 : 1 ≤ max 1 (max |q| (μ q)) := le_max_left _ _
      have hmq : |q| ≤ max 1 (max |q| (μ q)) := le_trans (le_max_left _ _) (le_max_right _ _)
      have hmμ : μ q ≤ max 1 (max |q| (μ q)) := le_trans (le_max_right _ _) (le_max_right _ _)
      calc 1 + ‖x‖
          ≤ 1 + |x 0| + |x 1| := by linarith
        _ ≤ (1 + |m| / B₀ + H) + B₀⁻¹ * |q| + B₀ * μ q := by linarith [hx0_abs, hx1_abs, hdiv]
        _ ≤ A + A * |q| + A * μ q := by
            have := mul_le_mul_of_nonneg_right hA_inv (abs_nonneg q)
            have := mul_le_mul_of_nonneg_right hA_B (hμ₀ q)
            linarith
        _ = A * (1 + |q| + μ q) := by ring
        _ ≤ A * (3 * max 1 (max |q| (μ q))) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = (3 * A) * max 1 (max |q| (μ q)) := by ring
    have hlog_le : Real.log (1 + ‖x‖) ≤ h q := by
      have hmax_pos : 0 < max 1 (max |q| (μ q)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      calc Real.log (1 + ‖x‖)
          ≤ Real.log ((3 * A) * max 1 (max |q| (μ q))) :=
            Real.log_le_log (by linarith [norm_nonneg x]) hnorm_le
        _ = Real.log (3 * A) + Real.log (max 1 (max |q| (μ q))) :=
            Real.log_mul (by positivity) (ne_of_gt hmax_pos)
        _ ≤ Real.log (3 * A) + (Real.posLog (μ q) + Real.posLog q) := by
            linarith [log_max_le_posLog q (μ q)]
        _ = h q := by simp [h]; ring
    exact mul_le_mul_of_nonneg_left hlog_le (rhoOut_nonneg B₀ L m μ T x)

private def rhoIn (B₀ L m r : ℝ) (χ : ℝ → ℝ) (μ : ℝ → ℝ) (T : Set ℝ) (x : E2) : ℝ :=
  if lineLabel B₀ (filMap B₀ L m r χ) x ∈ T ∧ x 1 ∈ Ioo 0 r
  then μ (lineLabel B₀ (filMap B₀ L m r χ) x) * r⁻¹ * filField B₀ L r χ x 1
  else 0

private lemma rhoIn_nonneg {B₀ L m r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r)
    {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q)
    (T : Set ℝ) (x : E2) :
    0 ≤ rhoIn B₀ L m r χ μ T x := by
  unfold rhoIn
  split_ifs
  · have hBpos : 0 < filField B₀ L r χ x 1 := by
      simpa [filField] using (filPsi_facts hB₀ hL hr hχ).2.1 x
    exact mul_nonneg (mul_nonneg (hμ₀ _) (inv_nonneg.mpr (le_of_lt hr))) (le_of_lt hBpos)
  · exact le_rfl

private lemma rhoIn_measurable {B₀ L m r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r)
    {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {μ : ℝ → ℝ} (hμm : Measurable μ)
    {T : Set ℝ} (hT : MeasurableSet T) :
    Measurable (rhoIn B₀ L m r χ μ T) := by
  obtain ⟨hψ_smooth, _, _⟩ := filPsi_facts hB₀ hL hr hχ
  have hlabel_cont : Continuous (lineLabel B₀ (filMap B₀ L m r χ)) := by
    have heq : lineLabel B₀ (filMap B₀ L m r χ) = fun x => m + filPsi B₀ L r χ x :=
      funext (lineLabel_filMap (ne_of_gt hB₀) χ)
    rw [heq]
    exact continuous_const.add hψ_smooth.continuous
  have hB1_cont : Continuous (fun x => filField B₀ L r χ x 1) := by
    have heq : (fun x => filField B₀ L r χ x 1) =
        fun x => fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 0 1) := by
      funext x; simp [filField]
    rw [heq]
    exact (hψ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hx1_meas : Measurable (fun x : E2 => x 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).measurable
  have hset : MeasurableSet {x : E2 | lineLabel B₀ (filMap B₀ L m r χ) x ∈ T ∧ x 1 ∈ Ioo 0 r} :=
    (hT.preimage hlabel_cont.measurable).inter (measurableSet_Ioo.preimage hx1_meas)
  exact Measurable.ite hset
    (((hμm.comp hlabel_cont.measurable).mul measurable_const).mul hB1_cont.measurable)
    measurable_const

private lemma rhoIn_indicator_integral {B₀ L m r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r)
    {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {μ : ℝ → ℝ} (hμ : Integrable μ)
    {T S : Set ℝ} (hT : MeasurableSet T) (hS : MeasurableSet S)
    {X : E2 → E2} (hX_def : IsDeformation X (filMap B₀ L m r χ))
    (hX_det : ∀ y, (fderiv ℝ X y).det = B₀ / filField B₀ L r χ (X y) 1) :
    Integrable (({x : E2 | lineLabel B₀ (filMap B₀ L m r χ) x ∈ S}).indicator
      (rhoIn B₀ L m r χ μ T)) ∧
      ∫ x in {x : E2 | lineLabel B₀ (filMap B₀ L m r χ) x ∈ S}, rhoIn B₀ L m r χ μ T x =
        ∫ q in S ∩ T, μ q := by
  let Y := filMap B₀ L m r χ
  let Sx : Set E2 := {x | lineLabel B₀ Y x ∈ S}
  have hlabel_meas : Measurable (lineLabel B₀ Y) := by
    have heq : lineLabel B₀ Y = fun x => m + filPsi B₀ L r χ x :=
      funext (lineLabel_filMap (ne_of_gt hB₀) χ)
    rw [heq]
    exact (continuous_const.add (filPsi_facts hB₀ hL hr hχ).1.continuous).measurable
  have hSx_meas : MeasurableSet Sx := hS.preimage hlabel_meas
  let g₁ : ℝ → ℝ := fun a₀ => (S ∩ T).indicator (fun q => B₀ * μ q) (B₀ * a₀)
  let g₂ : ℝ → ℝ := (Ioo 0 r).indicator (fun _ => r⁻¹)
  have hpull : (fun a : E2 => (fderiv ℝ X a).det • Sx.indicator (rhoIn B₀ L m r χ μ T) (X a)) =
      fun a : E2 => g₁ (a 0) * g₂ (a 1) := by
    funext a
    have hYX : Y (X a) = a := hX_def.left_inv a
    have hlab : lineLabel B₀ (filMap B₀ L m r χ) (X a) = B₀ * a 0 := by
      change lineLabel B₀ Y (X a) = B₀ * a 0
      simp [lineLabel, hYX]
    have hx1 : (X a) 1 = a 1 := by
      have h1 : (Y (X a)) 1 = (X a) 1 := by simp [Y, filMap]
      rw [← h1, hYX]
    have hBpos : 0 < filField B₀ L r χ (X a) 1 := by
      simpa [filField] using (filPsi_facts hB₀ hL hr hχ).2.1 (X a)
    have hBne : filField B₀ L r χ (X a) 1 ≠ 0 := ne_of_gt hBpos
    rw [smul_eq_mul, hX_det a]
    by_cases h1 : B₀ * a 0 ∈ S
    · by_cases h2 : B₀ * a 0 ∈ T
      · by_cases h3 : a 1 ∈ Ioo 0 r
        · have hSx : X a ∈ Sx := by simpa [Sx, Y, hlab] using h1
          have hST : B₀ * a 0 ∈ S ∩ T := ⟨h1, h2⟩
          have hcond : lineLabel B₀ (filMap B₀ L m r χ) (X a) ∈ T ∧ (X a) 1 ∈ Ioo 0 r :=
            ⟨by rwa [hlab], by rwa [hx1]⟩
          have hrho : rhoIn B₀ L m r χ μ T (X a) =
              μ (B₀ * a 0) * r⁻¹ * filField B₀ L r χ (X a) 1 := by
            rw [rhoIn, if_pos hcond, hlab]
          simp only [g₁, g₂, indicator_of_mem hSx, indicator_of_mem hST, indicator_of_mem h3, hrho]
          field_simp [hBne, ne_of_gt hr] <;> ring
        · have hnot : ¬(lineLabel B₀ (filMap B₀ L m r χ) (X a) ∈ T ∧ (X a) 1 ∈ Ioo 0 r) := by
            rw [hx1]; exact fun h => h3 h.2
          have hrho0 : rhoIn B₀ L m r χ μ T (X a) = 0 := by simp only [rhoIn, if_neg hnot]
          simp [g₂, hrho0, indicator_of_notMem h3]
      · have hnot : ¬(lineLabel B₀ (filMap B₀ L m r χ) (X a) ∈ T ∧ (X a) 1 ∈ Ioo 0 r) := by
          rw [hlab]; exact fun h => h2 h.1
        have hrho0 : rhoIn B₀ L m r χ μ T (X a) = 0 := by simp only [rhoIn, if_neg hnot]
        have hST : B₀ * a 0 ∉ S ∩ T := fun h => h2 h.2
        simp [g₁, hrho0, indicator_of_notMem hST]
    · have hSx : X a ∉ Sx := by simpa [Sx, Y, hlab] using h1
      have hST : B₀ * a 0 ∉ S ∩ T := fun h => h1 h.1
      simp [g₁, indicator_of_notMem hSx, indicator_of_notMem hST]
  have hg₁_int : Integrable g₁ volume :=
    ((hμ.const_mul B₀).indicator (hS.inter hT)).comp_mul_left' (ne_of_gt hB₀)
  have hg₂_int : Integrable g₂ volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp [Real.volume_Ioo]))
  have hprod_int : Integrable (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) (volume.prod volume) :=
    hg₁_int.mul_prod hg₂_int
  have h_e2_int : Integrable (fun a : E2 => g₁ (a 0) * g₂ (a 1)) volume :=
    (e2Equiv_mp.integrable_comp_emb e2Equiv.measurableEmbedding).mpr hprod_int
  obtain ⟨hdef_iff, hdef_eq⟩ := deformation_integral hX_def (Sx.indicator (rhoIn B₀ L m r χ μ T))
  have hint : Integrable (Sx.indicator (rhoIn B₀ L m r χ μ T)) volume := by
    rw [hdef_iff, hpull]
    exact h_e2_int
  refine ⟨hint, ?_⟩
  rw [← integral_indicator hSx_meas, hdef_eq, hpull]
  have h_eq_prod : ∫ a : E2, g₁ (a 0) * g₂ (a 1) =
      ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 ∂(volume.prod volume) := by
    exact (e2Equiv_mp.integral_comp' (g := fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2))
  rw [h_eq_prod, integral_prod_mul]
  have hg₁_val : ∫ a₀ : ℝ, g₁ a₀ = ∫ q in S ∩ T, μ q := by
    change ∫ a₀ : ℝ, (S ∩ T).indicator (fun q => B₀ * μ q) (B₀ * a₀) = _
    rw [Measure.integral_comp_mul_left ((S ∩ T).indicator (fun q => B₀ * μ q)) B₀,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hB₀), integral_indicator (hS.inter hT),
      integral_const_mul, inv_mul_cancel_left₀ (ne_of_gt hB₀)]
  have hg₂_val : ∫ a₁ : ℝ, g₂ a₁ = 1 := by
    simp only [g₂]
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), sub_zero, mul_inv_cancel₀ (ne_of_gt hr)]
  rw [hg₁_val, hg₂_val, mul_one]

/-! ### Steps 2--4: load, thermal, and gravitational bounds for `ρ_in + ρ_out` -/

private lemma rho_load_eq {B₀ L m r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r)
    {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q)
    (hμm : Measurable μ) (hμ : Integrable μ) {T : Set ℝ} (hT : MeasurableSet T)
    {X : E2 → E2} (hX_def : IsDeformation X (filMap B₀ L m r χ))
    (hX_det : ∀ y, (fderiv ℝ X y).det = B₀ / filField B₀ L r χ (X y) 1)
    (hρ_in_int : Integrable (rhoIn B₀ L m r χ μ T))
    (hρ_out_int : Integrable (rhoOut B₀ L m μ T))
    (p q : ℝ) (hpq : p ≤ q) :
    ∫ x in {x | lineLabel B₀ (filMap B₀ L m r χ) x ∈ Icc p q},
      (rhoIn B₀ L m r χ μ T x + rhoOut B₀ L m μ T x) = ∫ s in p..q, μ s := by
  let Y := filMap B₀ L m r χ
  let H : ℝ := 3 * (L / (2 * B₀))
  have hH : 0 < H := by dsimp only [H]; positivity
  let Sx : Set E2 := {x | lineLabel B₀ Y x ∈ Icc p q}
  have hlabel_meas : Measurable (lineLabel B₀ Y) := by
    have heq : lineLabel B₀ Y = fun x => m + filPsi B₀ L r χ x :=
      funext (lineLabel_filMap (ne_of_gt hB₀) χ)
    rw [heq]
    exact (continuous_const.add (filPsi_facts hB₀ hL hr hχ).1.continuous).measurable
  have hSx_meas : MeasurableSet Sx := measurableSet_Icc.preimage hlabel_meas
  have h_in_part : ∫ x in Sx, rhoIn B₀ L m r χ μ T x = ∫ s in Icc p q ∩ T, μ s :=
    (rhoIn_indicator_integral hB₀ hL hr hχ hμ hT measurableSet_Icc hX_def hX_det).2
  have h_out_part : ∫ x in Sx, rhoOut B₀ L m μ T x = ∫ s in Icc p q \ T, μ s := by
    rw [← integral_indicator hSx_meas]
    have hind_eq : Sx.indicator (rhoOut B₀ L m μ T) =
        fun x => rhoOut B₀ L m μ T x * (Icc p q).indicator (fun _ => (1 : ℝ)) (m + B₀ * x 0) := by
      funext x
      by_cases hx : rhoOut B₀ L m μ T x = 0
      · simp [indicator_apply, hx]
      · have hcond : m + B₀ * x 0 ∉ T ∧ x 1 ∈ Ioc H (H + B₀ * μ (m + B₀ * x 0)) := by
          unfold rhoOut at hx
          by_contra hc
          dsimp only [H] at hc
          exact hx (if_neg hc)
        have hnorm : 3 * (L / (2 * B₀)) ≤ ‖x‖ := by
          have h1 := e2_abs_one_le_norm x
          have hx1_pos : 0 < x 1 := lt_trans hH hcond.2.1
          rw [abs_of_pos hx1_pos] at h1
          dsimp only [H] at hcond
          linarith [hcond.2.1]
        have hpsi : filPsi B₀ L r χ x = B₀ * x 0 := (filPsi_facts hB₀ hL hr hχ).2.2 x hnorm
        have hlab : lineLabel B₀ Y x = m + B₀ * x 0 := by
          rw [lineLabel_filMap (ne_of_gt hB₀) χ x, hpsi]
        simp only [Sx, indicator_apply, mem_setOf_eq, hlab]
        by_cases hmem : m + B₀ * x 0 ∈ Icc p q
        · rw [if_pos hmem, if_pos hmem, mul_one]
        · rw [if_neg hmem, if_neg hmem, mul_zero]
    rw [hind_eq]
    have h_ind_meas : Measurable ((Icc p q).indicator (fun _ : ℝ => (1 : ℝ))) :=
      measurable_const.indicator measurableSet_Icc
    have h_ind_nonneg : ∀ s, 0 ≤ (Icc p q).indicator (fun _ : ℝ => (1 : ℝ)) s := fun s => by
      simp only [indicator_apply]; split_ifs <;> norm_num
    have h_mul_eq : (fun s => μ s * (Icc p q).indicator (fun _ : ℝ => (1 : ℝ)) s) =
        (Icc p q).indicator μ := by
      funext s; simp only [indicator_apply]; split_ifs <;> ring
    have h_mul_int : Integrable (fun s => μ s * (Icc p q).indicator (fun _ : ℝ => (1 : ℝ)) s) := by
      rw [h_mul_eq]; exact hμ.indicator measurableSet_Icc
    rw [(rhoOut_mul_integral L m hB₀ hμ₀ hμm hT h_ind_meas h_ind_nonneg h_mul_int).2]
    simp_rw [fun s => congr_fun h_mul_eq s]
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_comm, ← Set.diff_eq]
  have h_add : ∫ x in Sx, (rhoIn B₀ L m r χ μ T x + rhoOut B₀ L m μ T x) =
      (∫ x in Sx, rhoIn B₀ L m r χ μ T x) + ∫ x in Sx, rhoOut B₀ L m μ T x :=
    integral_add hρ_in_int.integrableOn hρ_out_int.integrableOn
  rw [h_add, h_in_part, h_out_part, ← setIntegral_union
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
    (measurableSet_Icc.diff hT) hμ.integrableOn hμ.integrableOn,
    Set.inter_union_diff, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hpq]

private lemma rho_thermal_int_and_bound {r C₁ C₂ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hC₂_ge : 1 ≤ C₂) {ρ_in ρ_out : E2 → ℝ}
    (hρ_in_nonneg : ∀ x, 0 ≤ ρ_in x) (hρ_in_meas : Measurable ρ_in)
    (hρ_in_int : Integrable ρ_in) (hρ_in_le : ∀ x, ρ_in x ≤ C₂ / r ^ 2)
    (hsub_ball : {x : E2 | 0 < ρ_in x} ⊆ Metric.closedBall (0 : E2) C₁)
    (hdisj : ∀ x, ρ_in x = 0 ∨ ρ_out x = 0)
    (hρ_out_log0 : ∀ x, ρ_out x * Real.log (ρ_out x) = 0) :
    Integrable (fun x : E2 => (ρ_in x + ρ_out x) * Real.log (ρ_in x + ρ_out x)) ∧
      ∫ x : E2, (ρ_in x + ρ_out x) * Real.log (ρ_in x + ρ_out x) ≤
        (∫ x : E2, ρ_in x) * (Real.log C₂ + 2 * Real.log (1 / r)) := by
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge
  have hball_fin : volume (Metric.closedBall (0 : E2) C₁) < ⊤ := measure_closedBall_lt_top
  have hρ_log_eq : ∀ x, (ρ_in x + ρ_out x) * Real.log (ρ_in x + ρ_out x) =
      ρ_in x * Real.log (ρ_in x) := by
    intro x
    rcases hdisj x with h0 | h0
    · simp [h0, hρ_out_log0]
    · simp [h0]
  have hth_int : Integrable (fun x : E2 => (ρ_in x + ρ_out x) * Real.log (ρ_in x + ρ_out x)) := by
    simp_rw [hρ_log_eq]
    let M : ℝ := C₂ / r ^ 2
    have hr2 : r ^ 2 ≤ 1 := by
      calc r ^ 2 = r * r := sq r
        _ ≤ 1 * 1 := mul_le_mul (le_of_lt hr1) (le_of_lt hr1) (le_of_lt hr) zero_le_one
        _ = 1 := one_mul 1
    have hC₂r2 : C₂ * r ^ 2 ≤ C₂ := by
      calc C₂ * r ^ 2 ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hr2 (le_of_lt hC₂_pos)
        _ = C₂ := mul_one C₂
    have hM1 : 1 ≤ M := by
      dsimp only [M]
      exact le_trans hC₂_ge ((le_div_iff₀ (sq_pos_of_pos hr)).mpr hC₂r2)
    let Bconst : ℝ := max 1 (M * Real.log M)
    have hdom : Integrable ((Metric.closedBall (0 : E2) C₁).indicator (fun _ => Bconst)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (by
          first | exact hball_fin | exact hball_fin.ne | exact Or.inl hball_fin | exact Or.inl hball_fin.ne))
    have hf_meas : Measurable (fun x : E2 => ρ_in x * Real.log (ρ_in x)) :=
      hρ_in_meas.mul (Real.measurable_log.comp hρ_in_meas)
    refine hdom.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    by_cases hx : ρ_in x = 0
    · rw [hx, zero_mul, abs_zero]
      simp only [indicator_apply]
      split_ifs
      · dsimp only [Bconst]; exact le_max_of_le_left zero_le_one
      · exact le_rfl
    · have hmem : x ∈ Metric.closedBall (0 : E2) C₁ :=
        hsub_ball (lt_of_le_of_ne (hρ_in_nonneg x) (Ne.symm hx))
      rw [indicator_of_mem hmem]
      exact abs_mul_log_le (hρ_in_nonneg x) (hρ_in_le x) hM1
  refine ⟨hth_int, ?_⟩
  have hlog_eq : Real.log (C₂ / r ^ 2) = Real.log C₂ + 2 * Real.log (1 / r) := by
    rw [Real.log_div (ne_of_gt hC₂_pos) (ne_of_gt (sq_pos_of_pos hr)), Real.log_pow,
      Nat.cast_ofNat, one_div, Real.log_inv]
    ring
  rw [← hlog_eq]
  have hpt : ∀ x, (ρ_in x + ρ_out x) * Real.log (ρ_in x + ρ_out x) ≤
      ρ_in x * Real.log (C₂ / r ^ 2) := by
    intro x
    rw [hρ_log_eq x]
    rcases eq_or_lt_of_le (hρ_in_nonneg x) with h0 | hpos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hρ_in_le x)) (le_of_lt hpos)
  calc ∫ x : E2, (ρ_in x + ρ_out x) * Real.log (ρ_in x + ρ_out x)
      ≤ ∫ x : E2, ρ_in x * Real.log (C₂ / r ^ 2) :=
        integral_mono hth_int (hρ_in_int.mul_const _) hpt
    _ = (∫ x : E2, ρ_in x) * Real.log (C₂ / r ^ 2) := integral_mul_const _ _

private lemma rho_gravity_int_and_bound {r C₁ C₂ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hC₁_pos : 0 < C₁) {ρ_in ρ_out : E2 → ℝ}
    (hρ_in_nonneg : ∀ x, 0 ≤ ρ_in x) (hρ_out_nonneg : ∀ x, 0 ≤ ρ_out x)
    (hρ_in_meas : Measurable ρ_in) (hρ_out_meas : Measurable ρ_out)
    (hρ_in_int : Integrable ρ_in) (hρ_out_int : Integrable ρ_out)
    (hρ_out_log_int : Integrable (fun x : E2 => ρ_out x * Real.log (1 + ‖x‖)))
    (hρ_in_supp : ∀ x, ρ_in x ≠ 0 → ‖x‖ ≤ C₁ * r)
    (hρ_in_le : ∀ x, ρ_in x ≤ C₂ / r ^ 2)
    (hρ_out_le1 : ∀ x, ρ_out x ≤ 1) :
    Integrable (fun p : E2 × E2 =>
      (ρ_in p.1 + ρ_out p.1) * (ρ_in p.2 + ρ_out p.2) * Real.log ‖p.1 - p.2‖)
      (volume.prod volume) ∧
      ∫ p : E2 × E2, (ρ_in p.1 + ρ_out p.1) * (ρ_in p.2 + ρ_out p.2) * Real.log ‖p.1 - p.2‖
        ∂(volume.prod volume) ≤
        (∫ x : E2, ρ_in x) ^ 2 * (Real.log (2 * C₁) - Real.log (1 / r)) +
        2 * (∫ x : E2, ρ_in x) * Real.log (1 + C₁) * (∫ x : E2, ρ_out x) +
        2 * (∫ x : E2, ρ_in x) * (∫ x : E2, ρ_out x * Real.log (1 + ‖x‖)) +
        2 * (∫ x : E2, ρ_out x) * (∫ x : E2, ρ_out x * Real.log (1 + ‖x‖)) := by
  let ρ : E2 → ℝ := fun x => ρ_in x + ρ_out x
  let m_T : ℝ := ∫ x : E2, ρ_in x
  let M_out : ℝ := ∫ x : E2, ρ_out x
  let L_out : ℝ := ∫ x : E2, ρ_out x * Real.log (1 + ‖x‖)
  have hM_out_nonneg : 0 ≤ M_out := integral_nonneg hρ_out_nonneg
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x => add_nonneg (hρ_in_nonneg x) (hρ_out_nonneg x)
  have hρ_meas : Measurable ρ := hρ_in_meas.add hρ_out_meas
  have hρ_int : Integrable ρ := hρ_in_int.add hρ_out_int
  have hC₁r : C₁ * r ≤ C₁ := by
    calc C₁ * r ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (le_of_lt hC₁_pos)
      _ = C₁ := mul_one C₁
  have hρ_in_norm_le : ∀ x, ρ_in x ≠ 0 → ‖x‖ ≤ C₁ := fun x hx =>
    le_trans (hρ_in_supp x hx) hC₁r
  have hρ_in_log_int : Integrable (fun x : E2 => ρ_in x * Real.log (1 + ‖x‖)) := by
    have hf_meas : Measurable (fun x : E2 => ρ_in x * Real.log (1 + ‖x‖)) :=
      hρ_in_meas.mul (Real.measurable_log.comp (measurable_const.add continuous_norm.measurable))
    refine (hρ_in_int.mul_const (Real.log (1 + C₁))).mono' hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hlog_nn : 0 ≤ Real.log (1 + ‖x‖) := Real.log_nonneg (by linarith [norm_nonneg x])
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_in_nonneg x) hlog_nn)]
    by_cases hx : ρ_in x = 0
    · simp [hx]
    · have hnorm : ‖x‖ ≤ C₁ := hρ_in_norm_le x hx
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith [norm_nonneg x]) (by linarith)) (hρ_in_nonneg x)
  have hρ_in_log_le : ∫ x : E2, ρ_in x * Real.log (1 + ‖x‖) ≤ m_T * Real.log (1 + C₁) := by
    calc ∫ x : E2, ρ_in x * Real.log (1 + ‖x‖)
        ≤ ∫ x : E2, ρ_in x * Real.log (1 + C₁) := by
          refine integral_mono hρ_in_log_int (hρ_in_int.mul_const _) fun x => ?_
          by_cases hx : ρ_in x = 0
          · simp [hx]
          · have hnorm : ‖x‖ ≤ C₁ := hρ_in_norm_le x hx
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by linarith [norm_nonneg x]) (by linarith)) (hρ_in_nonneg x)
      _ = m_T * Real.log (1 + C₁) := integral_mul_const _ _
  have hρ_log_int : Integrable (fun x : E2 => ρ x * Real.log (1 + ‖x‖)) := by
    have heq : (fun x : E2 => ρ x * Real.log (1 + ‖x‖)) =
        fun x => ρ_in x * Real.log (1 + ‖x‖) + ρ_out x * Real.log (1 + ‖x‖) := by
      funext x; simp only [ρ]; ring
    rw [heq]
    exact hρ_in_log_int.add hρ_out_log_int
  have hρ_bound : ∀ x, ρ x ≤ C₂ / r ^ 2 + 1 := fun x =>
    add_le_add (hρ_in_le x) (hρ_out_le1 x)
  have hgrav_int : Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖)
      (volume.prod volume) := by
    have hnear := integrable_mul_kNear hρ_meas hρ_nonneg hρ_int hρ_bound
    have hfar1 : Integrable (fun p : E2 × E2 => (ρ p.1 * Real.log (1 + ‖p.1‖)) * ρ p.2)
        (volume.prod volume) := hρ_log_int.mul_prod hρ_int
    have hfar2 : Integrable (fun p : E2 × E2 => ρ p.1 * (ρ p.2 * Real.log (1 + ‖p.2‖)))
        (volume.prod volume) := hρ_int.mul_prod hρ_log_int
    have hdom : Integrable (fun p : E2 × E2 =>
        ρ p.1 * ρ p.2 * kNear (p.1 - p.2) +
          ((ρ p.1 * Real.log (1 + ‖p.1‖)) * ρ p.2 +
            ρ p.1 * (ρ p.2 * Real.log (1 + ‖p.2‖)))) (volume.prod volume) :=
      hnear.add (hfar1.add hfar2)
    have hf_meas : Measurable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖) :=
      ((hρ_meas.comp measurable_fst).mul (hρ_meas.comp measurable_snd)).mul
        (Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)))
    refine hdom.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hρ_nonneg p.1) (hρ_nonneg p.2))]
    calc ρ p.1 * ρ p.2 * |Real.log ‖p.1 - p.2‖|
        ≤ ρ p.1 * ρ p.2 * (kNear (p.1 - p.2) + (Real.log (1 + ‖p.1‖) + Real.log (1 + ‖p.2‖))) :=
          mul_le_mul_of_nonneg_left (abs_log_norm_sub_le p.1 p.2)
            (mul_nonneg (hρ_nonneg p.1) (hρ_nonneg p.2))
      _ = ρ p.1 * ρ p.2 * kNear (p.1 - p.2) +
          ((ρ p.1 * Real.log (1 + ‖p.1‖)) * ρ p.2 +
            ρ p.1 * (ρ p.2 * Real.log (1 + ‖p.2‖))) := by ring
  have hpart_int : ∀ (f₁ f₂ : E2 → ℝ), Measurable f₁ → Measurable f₂ →
      (∀ x, 0 ≤ f₁ x ∧ f₁ x ≤ ρ x) → (∀ x, 0 ≤ f₂ x ∧ f₂ x ≤ ρ x) →
      Integrable (fun p : E2 × E2 => f₁ p.1 * f₂ p.2 * Real.log ‖p.1 - p.2‖)
        (volume.prod volume) := by
    intro f₁ f₂ hf₁m hf₂m hf₁ hf₂
    have hm : Measurable (fun p : E2 × E2 => f₁ p.1 * f₂ p.2 * Real.log ‖p.1 - p.2‖) :=
      ((hf₁m.comp measurable_fst).mul (hf₂m.comp measurable_snd)).mul
        (Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd)))
    refine hgrav_int.mono hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul (f₁ p.1 * f₂ p.2) (Real.log ‖p.1 - p.2‖),
      abs_mul (ρ p.1 * ρ p.2) (Real.log ‖p.1 - p.2‖),
      abs_of_nonneg (mul_nonneg (hf₁ p.1).1 (hf₂ p.2).1),
      abs_of_nonneg (mul_nonneg (hρ_nonneg p.1) (hρ_nonneg p.2))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hf₁ p.1).2 (hf₂ p.2).2 (hf₂ p.2).1 (hρ_nonneg p.1)) (abs_nonneg _)
  have h_in_le_ρ : ∀ x, 0 ≤ ρ_in x ∧ ρ_in x ≤ ρ x := fun x =>
    ⟨hρ_in_nonneg x, le_add_of_nonneg_right (hρ_out_nonneg x)⟩
  have h_out_le_ρ : ∀ x, 0 ≤ ρ_out x ∧ ρ_out x ≤ ρ x := fun x =>
    ⟨hρ_out_nonneg x, le_add_of_nonneg_left (hρ_in_nonneg x)⟩
  have hI1_int := hpart_int ρ_in ρ_in hρ_in_meas hρ_in_meas h_in_le_ρ h_in_le_ρ
  have hI2_int := hpart_int ρ_in ρ_out hρ_in_meas hρ_out_meas h_in_le_ρ h_out_le_ρ
  have hI3_int := hpart_int ρ_out ρ_in hρ_out_meas hρ_in_meas h_out_le_ρ h_in_le_ρ
  have hI4_int := hpart_int ρ_out ρ_out hρ_out_meas hρ_out_meas h_out_le_ρ h_out_le_ρ
  have hI1_le : ∫ p : E2 × E2, ρ_in p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
      m_T ^ 2 * (Real.log (2 * C₁) - Real.log (1 / r)) := by
    have hlog_eq : Real.log (2 * C₁ * r) = Real.log (2 * C₁) - Real.log (1 / r) := by
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt hr), one_div, Real.log_inv]
      ring
    rw [← hlog_eq]
    have hdom_int : Integrable (fun p : E2 × E2 => ρ_in p.1 * ρ_in p.2 * Real.log (2 * C₁ * r))
        (volume.prod volume) := (hρ_in_int.mul_prod hρ_in_int).mul_const _
    have hae : ∀ᵐ p : E2 × E2 ∂(volume.prod volume),
        ρ_in p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ ≤ ρ_in p.1 * ρ_in p.2 * Real.log (2 * C₁ * r) := by
      filter_upwards [ae_ne_prod_e2] with p hp
      by_cases h1 : ρ_in p.1 = 0
      · simp [h1]
      · by_cases h2 : ρ_in p.2 = 0
        · simp [h2]
        · have hpos : 0 < ‖p.1 - p.2‖ := norm_sub_pos_iff.mpr hp
          have hdist : ‖p.1 - p.2‖ ≤ 2 * C₁ * r := by
            have htri := norm_sub_le p.1 p.2
            have hn1 := hρ_in_supp p.1 h1
            have hn2 := hρ_in_supp p.2 h2
            have h2C : C₁ * r + C₁ * r = 2 * C₁ * r := by ring
            linarith only [htri, hn1, hn2, h2C]
          exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hdist)
            (mul_nonneg (hρ_in_nonneg p.1) (hρ_in_nonneg p.2))
    calc ∫ p : E2 × E2, ρ_in p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)
        ≤ ∫ p : E2 × E2, ρ_in p.1 * ρ_in p.2 * Real.log (2 * C₁ * r) ∂(volume.prod volume) :=
          integral_mono_ae hI1_int hdom_int hae
      _ = (∫ p : E2 × E2, ρ_in p.1 * ρ_in p.2 ∂(volume.prod volume)) * Real.log (2 * C₁ * r) :=
          integral_mul_const _ _
      _ = m_T ^ 2 * Real.log (2 * C₁ * r) := by
          rw [integral_prod_mul (f := ρ_in) (g := ρ_in), sq]
  have hI_cross : ∀ (f₁ f₂ : E2 → ℝ), (∀ x, 0 ≤ f₁ x) → (∀ x, 0 ≤ f₂ x) →
      Integrable f₁ → Integrable f₂ →
      Integrable (fun x => f₁ x * Real.log (1 + ‖x‖)) →
      Integrable (fun x => f₂ x * Real.log (1 + ‖x‖)) →
      Integrable (fun p : E2 × E2 => f₁ p.1 * f₂ p.2 * Real.log ‖p.1 - p.2‖)
        (volume.prod volume) →
      ∫ p : E2 × E2, f₁ p.1 * f₂ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
        (∫ x, f₁ x * Real.log (1 + ‖x‖)) * (∫ x, f₂ x) +
        (∫ x, f₁ x) * (∫ x, f₂ x * Real.log (1 + ‖x‖)) := by
    intro f₁ f₂ hf₁₀ hf₂₀ hf₁ hf₂ hf₁l hf₂l hprod
    have hd1 := hf₁l.mul_prod hf₂
    have hd2 := hf₁.mul_prod hf₂l
    calc ∫ p : E2 × E2, f₁ p.1 * f₂ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)
        ≤ ∫ p : E2 × E2, ((f₁ p.1 * Real.log (1 + ‖p.1‖)) * f₂ p.2 +
            f₁ p.1 * (f₂ p.2 * Real.log (1 + ‖p.2‖))) ∂(volume.prod volume) := by
          refine integral_mono hprod (hd1.add hd2) fun p => ?_
          calc f₁ p.1 * f₂ p.2 * Real.log ‖p.1 - p.2‖
              ≤ f₁ p.1 * f₂ p.2 * (Real.log (1 + ‖p.1‖) + Real.log (1 + ‖p.2‖)) :=
                mul_le_mul_of_nonneg_left (log_norm_sub_le p.1 p.2)
                  (mul_nonneg (hf₁₀ p.1) (hf₂₀ p.2))
            _ = (f₁ p.1 * Real.log (1 + ‖p.1‖)) * f₂ p.2 +
                f₁ p.1 * (f₂ p.2 * Real.log (1 + ‖p.2‖)) := by ring
      _ = (∫ p : E2 × E2, (f₁ p.1 * Real.log (1 + ‖p.1‖)) * f₂ p.2 ∂(volume.prod volume)) +
          ∫ p : E2 × E2, f₁ p.1 * (f₂ p.2 * Real.log (1 + ‖p.2‖)) ∂(volume.prod volume) :=
          integral_add hd1 hd2
      _ = (∫ x, f₁ x * Real.log (1 + ‖x‖)) * (∫ x, f₂ x) +
          (∫ x, f₁ x) * (∫ x, f₂ x * Real.log (1 + ‖x‖)) := by
          rw [integral_prod_mul (f := fun x => f₁ x * Real.log (1 + ‖x‖)) (g := f₂),
            integral_prod_mul (f := f₁) (g := fun y => f₂ y * Real.log (1 + ‖y‖))]
  have hI2_le : ∫ p : E2 × E2, ρ_in p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
      m_T * Real.log (1 + C₁) * M_out + m_T * L_out := by
    have h := hI_cross ρ_in ρ_out hρ_in_nonneg hρ_out_nonneg hρ_in_int hρ_out_int
      hρ_in_log_int hρ_out_log_int hI2_int
    have hmul := mul_le_mul_of_nonneg_right hρ_in_log_le hM_out_nonneg
    dsimp only [m_T, M_out, L_out] at hmul ⊢
    linarith only [h, hmul]
  have hI3_le : ∫ p : E2 × E2, ρ_out p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
      m_T * Real.log (1 + C₁) * M_out + m_T * L_out := by
    have h := hI_cross ρ_out ρ_in hρ_out_nonneg hρ_in_nonneg hρ_out_int hρ_in_int
      hρ_out_log_int hρ_in_log_int hI3_int
    have hmul := mul_le_mul_of_nonneg_left hρ_in_log_le hM_out_nonneg
    have hrhs : L_out * m_T + M_out * (m_T * Real.log (1 + C₁)) =
        m_T * Real.log (1 + C₁) * M_out + m_T * L_out := by ring
    dsimp only [m_T, M_out, L_out] at hmul hrhs ⊢
    linarith only [h, hmul, hrhs]
  have hI4_le : ∫ p : E2 × E2, ρ_out p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
      2 * M_out * L_out := by
    have h := hI_cross ρ_out ρ_out hρ_out_nonneg hρ_out_nonneg hρ_out_int hρ_out_int
      hρ_out_log_int hρ_out_log_int hI4_int
    have hrhs : L_out * M_out + M_out * L_out = 2 * M_out * L_out := by ring
    dsimp only [M_out, L_out] at hrhs ⊢
    linarith only [h, hrhs]
  have hgrav_eq : ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) =
      (∫ p : E2 × E2, ρ_in p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)) +
      (∫ p : E2 × E2, ρ_in p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)) +
      (∫ p : E2 × E2, ρ_out p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)) +
      (∫ p : E2 × E2, ρ_out p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)) := by
    have h12 : Integrable (fun p : E2 × E2 =>
        ρ_in p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ +
        ρ_in p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume) :=
      hI1_int.add hI2_int
    have h123 : Integrable (fun p : E2 × E2 =>
        (ρ_in p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ +
        ρ_in p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖) +
        ρ_out p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume) :=
      h12.add hI3_int
    have hfn : (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖) =
        fun p => ((ρ_in p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖ +
          ρ_in p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖) +
          ρ_out p.1 * ρ_in p.2 * Real.log ‖p.1 - p.2‖) +
          ρ_out p.1 * ρ_out p.2 * Real.log ‖p.1 - p.2‖ := by
      funext p; simp only [ρ]; ring
    rw [hfn, integral_add h123 hI4_int, integral_add h12 hI3_int, integral_add hI1_int hI2_int]
  have hgrav_le : ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
      m_T ^ 2 * (Real.log (2 * C₁) - Real.log (1 / r)) +
      2 * m_T * Real.log (1 + C₁) * M_out + 2 * m_T * L_out + 2 * M_out * L_out := by
    have hsum :
        (m_T ^ 2 * (Real.log (2 * C₁) - Real.log (1 / r))) +
        (m_T * Real.log (1 + C₁) * M_out + m_T * L_out) +
        (m_T * Real.log (1 + C₁) * M_out + m_T * L_out) +
        (2 * M_out * L_out) =
        m_T ^ 2 * (Real.log (2 * C₁) - Real.log (1 / r)) +
        2 * m_T * Real.log (1 + C₁) * M_out + 2 * m_T * L_out + 2 * M_out * L_out := by ring
    linarith only [hgrav_eq, hI1_le, hI2_le, hI3_le, hI4_le, hsum]
  exact ⟨hgrav_int, hgrav_le⟩

/-! ### Main theorem -/

/-- The gas of the lines with the labels in `T` is put into the layer `|x₂| < r` of the squeezed field, the other gas far above it. -/
theorem squeezed_filament {G cs Pe B₀ L m K σ : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hPe : 0 ≤ Pe) (hB₀ : 0 < B₀) (hL : 0 < L) (hσ₀ : 0 < σ)
    (hσ₁ : σ < 1) {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμm : Measurable μ) (hμ : Integrable μ)
    (hadm : IsAdmissibleLoad μ) {T : Set ℝ} (hT : MeasurableSet T) (hK : ∀ q ∈ T, μ q ≤ K) (hTL : ∀ q ∈ T, |q - m| ≤ (1 - σ) * (L / 2)) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → ∃ (ρ : E2 → ℝ) (X : E2 → E2),
      IsFilament B₀ μ ρ (filField B₀ L r χ) X (filMap B₀ L m r χ) ∧
      ∫ q in T, μ q ≤ ∫ y in Metric.closedBall 0 (C * r) ∩ {y | lineLabel B₀ (filMap B₀ L m r χ) y ∈ Icc (m - L / 2) (m + L / 2)}, ρ y ∧
      filamentEnergy G cs Pe 1 1 B₀ ρ (filField B₀ L r χ) ≤
        Real.log (1 / r) * (2 * cs ^ 2 * (∫ q in T, μ q) + L ^ 2 / (4 * Real.pi ^ 2) - G * (∫ q in T, μ q) ^ 2) + C := by
  let δ : ℝ := L / (2 * B₀)
  let H : ℝ := 3 * δ
  let α : ℝ := (1 - σ) * Real.pi / 2
  let c' : ℝ := Real.tan α
  let C₁ : ℝ := 3 * c' + 1
  let K' : ℝ := max K 0
  let C₂ : ℝ := max 1 (K' * L / (2 * Real.pi))
  have hδ : 0 < δ := by positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hα_pos : 0 < α := by
    have : 0 < 1 - σ := by linarith
    positivity
  have hα_lt : α < Real.pi / 2 := by
    dsimp only [α]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hc'_nonneg : 0 ≤ c' := by
    have h0 : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hα_mem : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hα_lt⟩
    simpa [c', Real.tan_zero] using Real.strictMonoOn_tan.monotoneOn h0 hα_mem (le_of_lt hα_pos)
  have hC₁_ge : 1 ≤ C₁ := by dsimp only [C₁]; linarith
  have hC₁_pos : 0 < C₁ := by linarith
  have hC₂_ge : 1 ≤ C₂ := le_max_left _ _
  have hK'₀ : 0 ≤ K' := le_max_right _ _
  have hK'_bound : ∀ q ∈ T, μ q ≤ K' := fun q hq => le_trans (hK q hq) (le_max_left _ _)
  let r₀ : ℝ := min 1 (δ / C₁)
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (div_pos hδ hC₁_pos)
  obtain ⟨C_mag, hC_mag⟩ := filField_energy hB₀ hL hχ
  let ρ_out : E2 → ℝ := rhoOut B₀ L m μ T
  obtain ⟨hρ_out_int, _, hρ_out_area⟩ := rhoOut_integrable_and_area hB₀ hμ₀ hμm hμ hT
  have hρ_out_log_int : Integrable (fun x : E2 => ρ_out x * Real.log (1 + ‖x‖)) :=
    rhoOut_log_integrable hB₀ hL hμ₀ hμm hμ hadm hT
  let m_T : ℝ := ∫ q in T, μ q
  let M_out : ℝ := ∫ x : E2, ρ_out x
  let L_out : ℝ := ∫ x : E2, ρ_out x * Real.log (1 + ‖x‖)
  let C_tot : ℝ :=
    cs ^ 2 * m_T * Real.log C₂ +
    Pe * (volume.real (Metric.closedBall (0 : E2) C₁) + volume.real {x : E2 | 0 < ρ_out x}) +
    C_mag +
    G * (m_T ^ 2 * Real.log (2 * C₁) + 2 * m_T * Real.log (1 + C₁) * M_out +
      2 * m_T * L_out + 2 * M_out * L_out)
  let C : ℝ := max C₁ C_tot
  have hC_ge_C₁ : C₁ ≤ C := le_max_left _ _
  have hC_ge_tot : C_tot ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos hC_ge_C₁
  refine ⟨C, r₀, hC_pos, hr₀_pos, ?_⟩
  intro r hr hrr₀
  have hr1 : r < 1 := lt_of_lt_of_le hrr₀ (min_le_left _ _)
  have hrC : C₁ * r < δ := by
    have : r < δ / C₁ := lt_of_lt_of_le hrr₀ (min_le_right _ _)
    exact (lt_div_iff₀' hC₁_pos).mp this
  have hrH : r < H := by
    have h1 : r ≤ C₁ * r := by
      calc r = 1 * r := (one_mul r).symm
        _ ≤ C₁ * r := mul_le_mul_of_nonneg_right hC₁_ge (le_of_lt hr)
    dsimp only [H]
    linarith only [h1, hrC, hδ]
  obtain ⟨X, _, hX_def, hX_field, hX_det, hX_sq⟩ := filMap_deformation hB₀ hL hr m hχ
  let Y := filMap B₀ L m r χ
  let B := filField B₀ L r χ
  let ρ_in : E2 → ℝ := rhoIn B₀ L m r χ μ T
  let ρ : E2 → ℝ := fun x => ρ_in x + ρ_out x
  have hρ_in_nonneg : ∀ x, 0 ≤ ρ_in x := rhoIn_nonneg hB₀ hL hr hχ hμ₀ T
  have hρ_out_nonneg : ∀ x, 0 ≤ ρ_out x := rhoOut_nonneg B₀ L m μ T
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x => add_nonneg (hρ_in_nonneg x) (hρ_out_nonneg x)
  have hρ_in_meas : Measurable ρ_in := rhoIn_measurable hB₀ hL hr hχ hμm hT
  have hρ_out_meas : Measurable ρ_out := rhoOut_measurable B₀ L m hμm hT
  have hρ_in_supp : ∀ x, ρ_in x ≠ 0 → ‖x‖ ≤ C₁ * r ∧ B x 1 ≤ L / (2 * Real.pi * r) := by
    intro x hx
    have hcond : lineLabel B₀ Y x ∈ T ∧ x 1 ∈ Ioo 0 r := by
      unfold ρ_in rhoIn at hx
      by_contra hc
      dsimp only [Y] at hc
      exact hx (if_neg hc)
    have hx1_abs : |x 1| < r := by
      rw [abs_of_pos hcond.2.1]; exact hcond.2.2
    exact fil_layer_pos_and_field hB₀ hL hr hσ₀ hσ₁ hχ hrC hx1_abs (hTL _ hcond.1)
  have hρ_in_le : ∀ x, ρ_in x ≤ C₂ / r ^ 2 := by
    intro x
    by_cases hx : ρ_in x = 0
    · rw [hx]; positivity
    · have hcond : lineLabel B₀ Y x ∈ T ∧ x 1 ∈ Ioo 0 r := by
        unfold ρ_in rhoIn at hx
        by_contra hc
        dsimp only [Y] at hc
        exact hx (if_neg hc)
      have hB_le : B x 1 ≤ L / (2 * Real.pi * r) := (hρ_in_supp x hx).2
      have hB_pos : 0 < B x 1 := by
        simpa [B, filField] using (filPsi_facts hB₀ hL hr hχ).2.1 x
      have hμ_le : μ (lineLabel B₀ Y x) ≤ K' := hK'_bound _ hcond.1
      have hval : ρ_in x = μ (lineLabel B₀ Y x) * r⁻¹ * B x 1 := by
        dsimp only [Y] at hcond
        simp only [ρ_in, rhoIn, if_pos hcond, Y, B]
      rw [hval]
      have h1 : μ (lineLabel B₀ Y x) * r⁻¹ * B x 1 ≤ K' * r⁻¹ * (L / (2 * Real.pi * r)) := by
        have h1' : μ (lineLabel B₀ Y x) * r⁻¹ ≤ K' * r⁻¹ :=
          mul_le_mul_of_nonneg_right hμ_le (inv_nonneg.mpr (le_of_lt hr))
        exact mul_le_mul h1' hB_le (le_of_lt hB_pos) (mul_nonneg hK'₀ (inv_nonneg.mpr (le_of_lt hr)))
      have h2 : K' * r⁻¹ * (L / (2 * Real.pi * r)) = (K' * L / (2 * Real.pi)) / r ^ 2 := by
        field_simp [ne_of_gt hr, ne_of_gt Real.pi_pos] <;> ring
      have h3 : (K' * L / (2 * Real.pi)) / r ^ 2 ≤ C₂ / r ^ 2 :=
        div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg r)
      linarith only [h1, h2, h3]
  have hdisj : ∀ x, ρ_in x = 0 ∨ ρ_out x = 0 := by
    intro x
    by_cases h : x 1 < r
    · right
      have hnot : ¬(m + B₀ * x 0 ∉ T ∧
          x 1 ∈ Ioc (3 * (L / (2 * B₀))) (3 * (L / (2 * B₀)) + B₀ * μ (m + B₀ * x 0))) := by
        intro ⟨_, h1, _⟩
        dsimp only [H, δ] at hrH
        linarith only [h, h1, hrH]
      simp only [ρ_out, rhoOut, if_neg hnot]
    · left
      have hnot : ¬(lineLabel B₀ (filMap B₀ L m r χ) x ∈ T ∧ x 1 ∈ Ioo 0 r) :=
        fun ⟨_, _, h2⟩ => h h2
      simp only [ρ_in, rhoIn, if_neg hnot]
  have hρ_in_univ := rhoIn_indicator_integral hB₀ hL hr hχ hμ hT MeasurableSet.univ hX_def hX_det
  have hρ_in_int : Integrable ρ_in := by
    simpa using hρ_in_univ.1
  have hρ_in_val : ∫ x : E2, ρ_in x = m_T := by
    simpa [m_T] using hρ_in_univ.2
  have hρ_int : Integrable ρ := hρ_in_int.add hρ_out_int
  have hload : ∀ p q : ℝ, p ≤ q →
      ∫ x in {x | lineLabel B₀ Y x ∈ Icc p q}, ρ x = ∫ s in p..q, μ s :=
    rho_load_eq hB₀ hL hr hχ hμ₀ hμm hμ hT hX_def hX_det hρ_in_int hρ_out_int
  have hsub_ball : {x : E2 | 0 < ρ_in x} ⊆ Metric.closedBall (0 : E2) C₁ := by
    intro x hx
    have hnorm : ‖x‖ ≤ C₁ * r := (hρ_in_supp x (ne_of_gt hx)).1
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ ≤ C₁ * r := hnorm
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (le_of_lt hr1) (le_of_lt hC₁_pos)
      _ = C₁ := mul_one C₁
  have hsub_union : {x : E2 | 0 < ρ x} ⊆
      Metric.closedBall (0 : E2) C₁ ∪ {x : E2 | 0 < ρ_out x} := by
    intro x hx
    rcases hdisj x with h0 | h0
    · right; simp [ρ, h0] at hx; exact hx
    · left; simp [ρ, h0] at hx; exact hsub_ball hx
  have hball_fin : volume (Metric.closedBall (0 : E2) C₁) < ⊤ := measure_closedBall_lt_top
  have harea : volume {x : E2 | 0 < ρ x} < ⊤ :=
    lt_of_le_of_lt (le_trans (measure_mono hsub_union) (measure_union_le _ _))
      (ENNReal.add_lt_top.mpr ⟨hball_fin, hρ_out_area⟩)
  have harea_le : volume.real {x : E2 | 0 < ρ x} ≤
      volume.real (Metric.closedBall (0 : E2) C₁) + volume.real {x : E2 | 0 < ρ_out x} := by
    have hρ_out_area' : volume {x : E2 | 0 < ρ_out x} < ⊤ := hρ_out_area
    rw [Measure.real, Measure.real, Measure.real,
      ← ENNReal.toReal_add hball_fin.ne hρ_out_area'.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hball_fin.ne, hρ_out_area'.ne⟩)
      (le_trans (measure_mono hsub_union) (measure_union_le _ _))
  obtain ⟨hth_int, hth_le⟩ := rho_thermal_int_and_bound hr hr1 hC₂_ge
    hρ_in_nonneg hρ_in_meas hρ_in_int hρ_in_le hsub_ball hdisj (rhoOut_mul_log_eq_zero B₀ L m μ T)
  rw [hρ_in_val] at hth_le
  obtain ⟨hgrav_int, hgrav_le⟩ := rho_gravity_int_and_bound hr hr1 hC₁_pos
    hρ_in_nonneg hρ_out_nonneg hρ_in_meas hρ_out_meas hρ_in_int hρ_out_int hρ_out_log_int
    (fun x hx => (hρ_in_supp x hx).1) hρ_in_le (rhoOut_le_one B₀ L m μ T)
  rw [hρ_in_val] at hgrav_le
  refine ⟨ρ, X, ?_, ?_, ?_⟩
  · exact
      { deformation := hX_def
        field := hX_field
        field_sq := hX_sq
        nonneg := hρ_nonneg
        integrable := hρ_int
        load := hload
        area := harea
        thermal := hth_int
        gravity := hgrav_int }
  · let Sball : Set E2 :=
      Metric.closedBall 0 (C * r) ∩ {y | lineLabel B₀ Y y ∈ Icc (m - L / 2) (m + L / 2)}
    have hlabel_meas : Measurable (lineLabel B₀ Y) := by
      have heq : lineLabel B₀ Y = fun x => m + filPsi B₀ L r χ x :=
        funext (lineLabel_filMap (ne_of_gt hB₀) χ)
      rw [heq]
      exact (continuous_const.add (filPsi_facts hB₀ hL hr hχ).1.continuous).measurable
    have hSball_meas : MeasurableSet Sball :=
      measurableSet_closedBall.inter (measurableSet_Icc.preimage hlabel_meas)
    change m_T ≤ ∫ y in Sball, ρ y
    rw [← integral_indicator hSball_meas, ← hρ_in_val]
    refine integral_mono hρ_in_int (hρ_int.indicator hSball_meas) fun y => ?_
    by_cases hy : ρ_in y = 0
    · rw [hy]
      exact indicator_nonneg (fun _ _ => hρ_nonneg _) y
    · have hcond : lineLabel B₀ Y y ∈ T ∧ y 1 ∈ Ioo 0 r := by
        unfold ρ_in rhoIn at hy
        by_contra hc
        dsimp only [Y] at hc
        exact hy (if_neg hc)
      have hy_ball : y ∈ Metric.closedBall (0 : E2) (C * r) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (hρ_in_supp y hy).1 (mul_le_mul_of_nonneg_right hC_ge_C₁ (le_of_lt hr))
      have hy_icc : lineLabel B₀ Y y ∈ Icc (m - L / 2) (m + L / 2) := by
        have hab := abs_le.mp (hTL _ hcond.1)
        have hLσ : (1 - σ) * (L / 2) ≤ L / 2 := by
          calc (1 - σ) * (L / 2) ≤ 1 * (L / 2) :=
                mul_le_mul_of_nonneg_right (by linarith only [hσ₀]) (by positivity)
            _ = L / 2 := one_mul _
        exact ⟨by linarith only [hab.1, hLσ], by linarith only [hab.2, hLσ]⟩
      have hy_Sball : y ∈ Sball := ⟨hy_ball, hy_icc⟩
      rw [indicator_of_mem hy_Sball]
      dsimp only [ρ]
      exact le_add_of_nonneg_right (hρ_out_nonneg y)
  · simp only [filamentEnergy, div_one]
    have hth_term : cs ^ 2 * ∫ x, ρ x * Real.log (ρ x) ≤
        Real.log (1 / r) * (2 * cs ^ 2 * m_T) + cs ^ 2 * m_T * Real.log C₂ := by
      calc cs ^ 2 * ∫ x, ρ x * Real.log (ρ x)
          ≤ cs ^ 2 * (m_T * (Real.log C₂ + 2 * Real.log (1 / r))) :=
            mul_le_mul_of_nonneg_left hth_le (sq_nonneg cs)
        _ = Real.log (1 / r) * (2 * cs ^ 2 * m_T) + cs ^ 2 * m_T * Real.log C₂ := by ring
    have hPe_term : Pe * volume.real {x | 0 < ρ x} ≤
        Pe * (volume.real (Metric.closedBall (0 : E2) C₁) + volume.real {x : E2 | 0 < ρ_out x}) :=
      mul_le_mul_of_nonneg_left harea_le hPe
    have hmag_term : magEnergy (fun x => B x - B₀ • ey) ≤
        L ^ 2 / (4 * Real.pi ^ 2) * Real.log (1 / r) + C_mag :=
      hC_mag r hr hr1
    have hgrav_term : G * ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
        Real.log (1 / r) * (-G * m_T ^ 2) +
        G * (m_T ^ 2 * Real.log (2 * C₁) + 2 * m_T * Real.log (1 + C₁) * M_out +
          2 * m_T * L_out + 2 * M_out * L_out) := by
      calc G * ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)
          ≤ G * (m_T ^ 2 * (Real.log (2 * C₁) - Real.log (1 / r)) +
              2 * m_T * Real.log (1 + C₁) * M_out + 2 * m_T * L_out + 2 * M_out * L_out) :=
            mul_le_mul_of_nonneg_left hgrav_le (le_of_lt hG)
        _ = Real.log (1 / r) * (-G * m_T ^ 2) +
            G * (m_T ^ 2 * Real.log (2 * C₁) + 2 * m_T * Real.log (1 + C₁) * M_out +
              2 * m_T * L_out + 2 * M_out * L_out) := by ring
    have hsum_rhs :
        (Real.log (1 / r) * (2 * cs ^ 2 * m_T) + cs ^ 2 * m_T * Real.log C₂) +
        Pe * (volume.real (Metric.closedBall (0 : E2) C₁) + volume.real {x : E2 | 0 < ρ_out x}) +
        (L ^ 2 / (4 * Real.pi ^ 2) * Real.log (1 / r) + C_mag) +
        (Real.log (1 / r) * (-G * m_T ^ 2) +
          G * (m_T ^ 2 * Real.log (2 * C₁) + 2 * m_T * Real.log (1 + C₁) * M_out +
            2 * m_T * L_out + 2 * M_out * L_out)) =
        Real.log (1 / r) * (2 * cs ^ 2 * m_T + L ^ 2 / (4 * Real.pi ^ 2) - G * m_T ^ 2) + C_tot := by
      dsimp only [C_tot]; ring
    change cs ^ 2 * (∫ x, ρ x * Real.log (ρ x)) + Pe * volume.real {x | 0 < ρ x} +
        magEnergy (fun x => B x - B₀ • ey) +
        G * ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) ≤
        Real.log (1 / r) * (2 * cs ^ 2 * m_T + L ^ 2 / (4 * Real.pi ^ 2) - G * m_T ^ 2) + C
    linarith only [hth_term, hPe_term, hmag_term, hgrav_term, hsum_rhs, hC_ge_tot]

end MagneticThreshold

end
