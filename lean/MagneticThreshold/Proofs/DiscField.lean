/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.OverPoint

/-! # The explicit field of a smoothed thin disk -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- Bounded and Lipschitz. -/
def IsBL (f : E3 → ℝ) : Prop := (∃ C, ∀ x, |f x| ≤ C) ∧ ∃ K : ℝ≥0, LipschitzWith K f

theorem IsBL.mul {f g : E3 → ℝ} (hf : IsBL f) (hg : IsBL g) : IsBL fun x => f x * g x := by
  obtain ⟨⟨C, hC⟩, K, hK⟩ := hf
  obtain ⟨⟨D, hD⟩, L, hL⟩ := hg
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  refine ⟨⟨C * D, fun x => ?_⟩, (C * L + D * K).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hC x) (hD x) (abs_nonneg _) hC₀
  · have h1 := hK.dist_le_mul x y
    have h2 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e, Real.coe_toNNReal _ (by positivity), add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul (hC x) h2 (abs_nonneg _) hC₀
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul (hD y) h1 (abs_nonneg _) hD₀

/-- The quotient of a function by a larger one that is bounded away from zero. -/
theorem isBL_div {u N : E3 → ℝ} {c : ℝ} (hc : 0 < c) (hN : ∀ x, c ≤ N x) (hu : ∀ x, |u x| ≤ N x) {K L : ℝ≥0} (hK : LipschitzWith K u) (hL : LipschitzWith L N) :
    IsBL fun x => u x / N x := by
  have hpos : ∀ x, 0 < N x := fun x => hc.trans_le (hN x)
  refine ⟨⟨1, fun x => ?_⟩, ((K + L) / c : ℝ).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · rw [abs_div, abs_of_pos (hpos x), div_le_one (hpos x)]
    exact hu x
  · have h1 := hK.dist_le_mul x y
    have h2 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    have e : u x / N x - u y / N y = ((u x - u y) + u y / N y * (N y - N x)) / N x := by
      have := (hpos x).ne'
      have := (hpos y).ne'
      field_simp
      ring
    rw [e, Real.coe_toNNReal _ (by positivity), abs_div, abs_of_pos (hpos x), div_le_iff₀ (hpos x)]
    have h3 : |u y / N y| ≤ 1 := by
      rw [abs_div, abs_of_pos (hpos y), div_le_one (hpos y)]
      exact hu y
    have h4 : |(u x - u y) + u y / N y * (N y - N x)| ≤ (K + L) * dist x y := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_sub_comm (N y)]
      nlinarith [mul_le_mul h3 h2 (abs_nonneg _) zero_le_one]
    refine h4.trans ?_
    have h5 : (K + L : ℝ) * dist x y = (K + L) / c * dist x y * c := by field_simp
    rw [h5]
    exact mul_le_mul_of_nonneg_left (hN x) (by positivity)

theorem isBL_inv {N : E3 → ℝ} {c : ℝ} (hc : 0 < c) (hN : ∀ x, c ≤ N x) {L : ℝ≥0} (hL : LipschitzWith L N) : IsBL fun x => (N x)⁻¹ := by
  have h := isBL_div (u := fun _ => c) hc hN (fun x => by rw [abs_of_pos hc]; exact hN x) (LipschitzWith.const c) hL
  have h1 : IsBL fun _ : E3 => c⁻¹ := ⟨⟨|c⁻¹|, fun _ => le_rfl⟩, 0, LipschitzWith.const _⟩
  have h2 := h1.mul h
  convert h2 using 2 with x
  field_simp

theorem lipschitz_coord (i : Fin 3) : LipschitzWith 1 fun x : E3 => x i :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact PiLp.norm_apply_le (x - y) i

theorem normSq_E3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem lipschitz_sqrt_sq_add (ε : ℝ) : LipschitzWith 1 fun z : ℝ => √(z ^ 2 + ε ^ 2) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h : ∀ z : ℝ, √(z ^ 2 + ε ^ 2) = ‖(!₂[z, ε] : E2)‖ := fun z => by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, h, h]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  have h1 : (!₂[z, ε] : E2) - !₂[z', ε] = !₂[z - z', 0] := by ext i; fin_cases i <;> simp
  rw [h1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

theorem discHeight_pos {a ε : ℝ} (ha : 0 < a) (x : E3) : 0 < discHeight a ε x ∧ |x 2| < discHeight a ε x := by
  have h1 : |x 2| ≤ √(x 2 ^ 2 + ε ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg ε])
  have h2 : 0 ≤ √(x 2 ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
  unfold discHeight
  constructor <;> linarith

theorem lipschitz_discHeight (a ε : ℝ) : LipschitzWith 1 (discHeight a ε) := by
  have h := (lipschitz_sqrt_sq_add ε).comp (lipschitz_coord 2)
  rw [one_mul] at h
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := h.dist_le_mul x y
  simp only [Function.comp_apply, Real.dist_eq, discHeight, add_sub_add_left_eq_sub] at h1 ⊢
  exact h1

theorem discSq_facts {a ε : ℝ} (ha : 0 < a) (x : E3) : a ^ 2 ≤ discSq a ε x ∧ ‖x‖ ^ 2 ≤ discSq a ε x ∧ 0 < discSq a ε x ∧ a ≤ √(discSq a ε x) ∧ ‖x‖ ≤ √(discSq a ε x) ∧
    √(discSq a ε x) ^ 2 = discSq a ε x := by
  obtain ⟨h1, h2⟩ := discHeight_pos (ε := ε) ha x
  have h3 : a ≤ discHeight a ε x := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have h4 : a ^ 2 ≤ discSq a ε x := by
    unfold discSq
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h5 : ‖x‖ ^ 2 ≤ discSq a ε x := by
    rw [normSq_E3]
    unfold discSq
    have h6 : x 2 ^ 2 ≤ discHeight a ε x ^ 2 := by
      rw [← sq_abs (x 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
    linarith
  have h7 : 0 < discSq a ε x := lt_of_lt_of_le (by positivity) h4
  exact ⟨h4, h5, h7, Real.le_sqrt_of_sq_le h4, Real.le_sqrt_of_sq_le h5, Real.sq_sqrt h7.le⟩

theorem sqrt_discSq (a ε : ℝ) (x : E3) : √(discSq a ε x) = ‖(!₂[x 0, x 1, discHeight a ε x] : E3)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [discSq]

theorem lipschitz_sqrt_discSq (a ε : ℝ) : LipschitzWith 1 fun x => √(discSq a ε x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, sqrt_discSq, sqrt_discSq, dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h1 := (lipschitz_sqrt_sq_add ε).dist_le_mul (x 2) (y 2)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
  have h2 : (discHeight a ε x - discHeight a ε y) ^ 2 ≤ (x 2 - y 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (x 2 - y 2)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    simpa [discHeight] using h1
  rw [normSq_E3, normSq_E3]
  simp only [PiLp.sub_apply, PiLp.toLp_apply]
  simpa using h2

theorem discField_apply (a ε : ℝ) (x : E3) : discField a ε x 0 = x 2 / √(x 2 ^ 2 + ε ^ 2) * x 0 / √(discSq a ε x) ^ 3 ∧
    discField a ε x 1 = x 2 / √(x 2 ^ 2 + ε ^ 2) * x 1 / √(discSq a ε x) ^ 3 ∧ discField a ε x 2 = discHeight a ε x / √(discSq a ε x) ^ 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [discField, div_eq_mul_inv, mul_comm]

theorem slope_facts {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 < √(z ^ 2 + ε ^ 2) ∧ (z / √(z ^ 2 + ε ^ 2)) ^ 2 ≤ 1 ∧ ε ≤ √(z ^ 2 + ε ^ 2) ∧ |z| ≤ √(z ^ 2 + ε ^ 2) := by
  have h1 : 0 < z ^ 2 + ε ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.2 h1, ?_, Real.le_sqrt_of_sq_le (by nlinarith), Real.abs_le_sqrt (by nlinarith)⟩
  rw [div_pow, Real.sq_sqrt h1.le, div_le_one h1]
  nlinarith

theorem contDiff_slope {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ fun x : E3 => x 2 / √(x 2 ^ 2 + ε ^ 2) := by
  have h2 : ContDiff ℝ ∞ fun y : E3 => y 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  exact h2.div (((h2.pow 2).add contDiff_const).sqrt fun x => by positivity) fun x => (slope_facts hε (x 2)).1.ne'

theorem contDiff_discHeight {a ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (discHeight a ε) := by
  have h2 : ContDiff ℝ ∞ fun y : E3 => y 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  exact contDiff_const.add (((h2.pow 2).add contDiff_const).sqrt fun x => by positivity)

theorem contDiff_sqrt_discSq {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ContDiff ℝ ∞ fun x => √(discSq a ε x) := by
  have h0 : ContDiff ℝ ∞ fun y : E3 => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun y : E3 => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  exact (((h0.pow 2).add (h1.pow 2)).add ((contDiff_discHeight hε).pow 2)).sqrt fun x => (discSq_facts ha x).2.2.1.ne'

theorem discField_smooth {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ContDiff ℝ ∞ (discField a ε) ∧ ContDiff ℝ ∞ (discPot a ε) := by
  have h0 : ContDiff ℝ ∞ fun y : E3 => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun y : E3 => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  have hR := contDiff_sqrt_discSq ha hε
  have hR0 : ∀ x : E3, √(discSq a ε x) ≠ 0 := fun x => (ha.trans_le (discSq_facts ha x).2.2.2.1).ne'
  refine ⟨?_, hR.inv hR0⟩
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun x => (discField_apply a ε x).1)) ?_
    exact ((contDiff_slope hε).mul h0).div (hR.pow 3) fun x => pow_ne_zero 3 (hR0 x)
  · refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun x => (discField_apply a ε x).2.1)) ?_
    exact ((contDiff_slope hε).mul h1).div (hR.pow 3) fun x => pow_ne_zero 3 (hR0 x)
  · refine Eq.mpr (congrArg (ContDiff ℝ ∞) (funext fun x => (discField_apply a ε x).2.2)) ?_
    exact (contDiff_discHeight hε).div (hR.pow 3) fun x => pow_ne_zero 3 (hR0 x)

theorem hasFDerivAt_discHeight {a ε : ℝ} (hε : 0 < ε) (x : E3) :
    HasFDerivAt (discHeight a ε) ((x 2 / √(x 2 ^ 2 + ε ^ 2)) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) x := by
  have h1 : 0 < x 2 ^ 2 + ε ^ 2 := by positivity
  have h : HasDerivAt (fun z : ℝ => a + √(z ^ 2 + ε ^ 2)) (x 2 / √(x 2 ^ 2 + ε ^ 2)) (x 2) := by
    have h2 := (((hasDerivAt_pow 2 (x 2)).add_const (ε ^ 2)).sqrt h1.ne').const_add a
    convert h2 using 1
    field_simp
    simp [mul_comm]
  have h3 : HasDerivAt (fun z : ℝ => a + √(z ^ 2 + ε ^ 2)) (x 2 / √(x 2 ^ 2 + ε ^ 2)) ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ) x) := h
  have h4 := h3.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  exact h4

/-- The derivative of `√d`. -/
theorem hasFDerivAt_sqrt_discSq {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (x : E3) :
    HasFDerivAt (fun x => √(discSq a ε x)) ((√(discSq a ε x))⁻¹ • (x 0 • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) + x 1 • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) +
      (discHeight a ε x * (x 2 / √(x 2 ^ 2 + ε ^ 2))) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ))) x := by
  have h0 : HasFDerivAt (fun y : E3 => y 0) (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E3 => y 1) (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd := (discSq_facts (ε := ε) ha x).2.2.1
  have hR : 0 < √(discSq a ε x) := Real.sqrt_pos.2 hd
  have h2 := (((h0.pow 2).add (h1.pow 2)).add ((hasFDerivAt_discHeight (a := a) hε x).pow 2)).sqrt hd.ne'
  refine h2.congr_fderiv ?_
  ext v
  change _ = (√(discSq a ε x))⁻¹ * (x 0 * v 0 + x 1 * v 1 + discHeight a ε x * (x 2 / √(x 2 ^ 2 + ε ^ 2)) * v 2)
  change 1 / (2 * √(discSq a ε x)) * (_ + _ + _) = _
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.proj_apply]
  have hw := (slope_facts hε (x 2)).1.ne'
  field_simp
  simp
  field_simp

/-- The size of the field and of the gradient of the potential is at most `1 / (x² + y² + t²)`. -/
theorem discField_norm_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (x : E3) :
    ‖discField a ε x‖ ≤ (discSq a ε x)⁻¹ ∧ ‖fderiv ℝ (discPot a ε) x‖ ≤ (discSq a ε x)⁻¹ := by
  obtain ⟨-, -, hd, hRa, -, hR2⟩ := discSq_facts (ε := ε) ha x
  obtain ⟨-, hs, -, -⟩ := slope_facts hε (x 2)
  set R := √(discSq a ε x) with hR
  set s := x 2 / √(x 2 ^ 2 + ε ^ 2) with hsdef
  set t := discHeight a ε x with ht
  have hRpos : 0 < R := ha.trans_le hRa
  have hdeq : R ^ 2 = x 0 ^ 2 + x 1 ^ 2 + t ^ 2 := hR2
  constructor
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    obtain ⟨e0, e1, e2⟩ := discField_apply a ε x
    rw [normSq_E3, e0, e1, e2, ← hsdef, ← ht, ← hR, ← hR2]
    have h1 : (s * x 0 / R ^ 3) ^ 2 + (s * x 1 / R ^ 3) ^ 2 + (t / R ^ 3) ^ 2 = (s ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + t ^ 2) / R ^ 6 := by
      field_simp
    have h2 : ((R ^ 2)⁻¹) ^ 2 = R ^ 2 / R ^ 6 := by
      field_simp
    rw [h1, h2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hdeq]
    nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 := (hasDerivAt_inv hRpos.ne').comp_hasFDerivAt x (hasFDerivAt_sqrt_discSq (ε := ε) ha hε x)
    have h2 : fderiv ℝ (discPot a ε) x v = -(R ^ 2)⁻¹ * (R⁻¹ * (x 0 * v 0 + x 1 * v 1 + t * s * v 2)) := by
      have h3 : discPot a ε = Inv.inv ∘ fun x => √(discSq a ε x) := rfl
      rw [h3, h1.fderiv]
      rfl
    have h4 : (x 0 * v 0 + x 1 * v 1 + t * s * v 2) ^ 2 ≤ (R * ‖v‖) ^ 2 := by
      rw [mul_pow, normSq_E3 v, hdeq]
      have h5 : (x 0 * v 0 + x 1 * v 1 + t * s * v 2) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2 + (t * s) ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
        nlinarith [sq_nonneg (x 0 * v 1 - x 1 * v 0), sq_nonneg (x 0 * v 2 - t * s * v 0), sq_nonneg (x 1 * v 2 - t * s * v 1)]
      refine h5.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h6 : (t * s) ^ 2 ≤ t ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) hs
      linarith
    have h7 : |x 0 * v 0 + x 1 * v 1 + t * s * v 2| ≤ R * ‖v‖ := abs_le_of_sq_le_sq h4 (by positivity)
    rw [h2, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (R ^ 2)⁻¹), abs_of_pos (by positivity : 0 < R⁻¹), ← hR2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ hRpos]
    exact h7

/-- A smooth field whose divergence is zero at every point has the weak divergence zero. -/
theorem weakDiv_zero_of_divergence {F : E3 → E3} (hF : ContDiff ℝ ∞ F) (h : ∀ x, ∑ i, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) = 0) : HasWeakDiv F 0 := by
  refine ⟨hF.continuous.locallyIntegrable, (continuous_const (y := (0 : ℝ))).locallyIntegrable, fun φ hφ => ?_⟩
  have hFi : ∀ i, ContDiff ℝ ∞ fun y => F y i := fun i => (contDiff_euclidean.1 hF) i
  have hdφ : ∀ v, Continuous fun x => fderiv ℝ φ x v := fun v => (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdF : ∀ i v, Continuous fun x => fderiv ℝ (fun y => F y i) x v := fun i v => ((hFi i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hsφ : ∀ v, HasCompactSupport fun x => fderiv ℝ φ x v := fun v => hφ.2.fderiv_apply (𝕜 := ℝ) v
  have i1 : ∀ i : Fin 3, Integrable fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i := fun i =>
    ((hdφ _).mul (hFi i).continuous).integrable_of_hasCompactSupport (hsφ _).mul_right
  have i2 : ∀ i : Fin 3, Integrable fun x => φ x * fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) := fun i =>
    (hφ.1.continuous.mul (hdF i _)).integrable_of_hasCompactSupport hφ.2.mul_right
  have i3 : ∀ i : Fin 3, Integrable fun x => φ x * F x i := fun i =>
    (hφ.1.continuous.mul (hFi i).continuous).integrable_of_hasCompactSupport hφ.2.mul_right
  have hparts : ∀ i : Fin 3, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i = -∫ x, φ x * fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1) := by
    intro i
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3)) (v := EuclideanSpace.single i 1) (i1 i) (i2 i) (i3 i)
      (fun x _ => hφ.1.differentiable (by simp) x) (fun x _ => (hFi i).differentiable (by simp) x)
    rw [h1, neg_neg]
  have hexp : ∀ x, fderiv ℝ φ x (F x) = ∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i := by
    intro x
    have h1 : F x = ∑ i, F x i • (EuclideanSpace.single i 1 : E3) := by
      rw [Fin.sum_univ_three]
      ext j
      fin_cases j <;> simp
    conv_lhs => rw [h1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => i1 i]
  simp_rw [hparts]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i]
  simp_rw [← Finset.mul_sum, h]
  simp

theorem lipschitz_of_coords {F : E3 → E3} (h : ∀ i, ∃ K : ℝ≥0, LipschitzWith K fun x => F x i) : ∃ K : ℝ≥0, LipschitzWith K F := by
  choose K hK using h
  refine ⟨K 0 + K 1 + K 2, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 : ∀ i, |F x i - F y i| ≤ K i * dist x y := fun i => by simpa [Real.dist_eq] using (hK i).dist_le_mul x y
  rw [dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [normSq_E3]
  simp only [PiLp.sub_apply]
  have hs : ∀ i, (F x i - F y i) ^ 2 ≤ (K i * dist x y) ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
  have p : ∀ i, (0 : ℝ) ≤ K i * dist x y := fun i => by positivity
  push_cast
  nlinarith [hs 0, hs 1, hs 2, mul_nonneg (p 0) (p 1), mul_nonneg (p 0) (p 2), mul_nonneg (p 1) (p 2)]

theorem discField_regular {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : IsRegularField (discField a ε) := by
  have hRa : ∀ x : E3, a ≤ √(discSq a ε x) := fun x => (discSq_facts ha x).2.2.2.1
  have hRpos : ∀ x : E3, 0 < √(discSq a ε x) := fun x => ha.trans_le (hRa x)
  have hRL := lipschitz_sqrt_discSq a ε
  refine ⟨⟨(a ^ 2)⁻¹, fun x => (discField_norm_le ha hε x).1.trans (inv_anti₀ (by positivity) (discSq_facts ha x).1)⟩, ?_, ?_⟩
  · have hρ : IsBL fun x => (√(discSq a ε x))⁻¹ := isBL_inv ha hRa hRL
    have hs : IsBL fun x : E3 => x 2 / √(x 2 ^ 2 + ε ^ 2) := by
      have h1 := (lipschitz_sqrt_sq_add ε).comp (lipschitz_coord 2)
      exact isBL_div hε (fun x => (slope_facts hε (x 2)).2.2.1) (fun x => (slope_facts hε (x 2)).2.2.2) (lipschitz_coord 2) h1
    have hcoord : ∀ i : Fin 3, |(1 : ℝ)| = 1 := fun _ => abs_one
    have hle : ∀ (x : E3) (u : ℝ), u ^ 2 ≤ discSq a ε x → |u| ≤ √(discSq a ε x) := fun x u hu => Real.abs_le_sqrt hu
    have h0 : IsBL fun x : E3 => x 0 / √(discSq a ε x) := isBL_div ha hRa (fun x => hle x _ (by unfold discSq; nlinarith [sq_nonneg (x 1), sq_nonneg (discHeight a ε x)])) (lipschitz_coord 0) hRL
    have h1 : IsBL fun x : E3 => x 1 / √(discSq a ε x) := isBL_div ha hRa (fun x => hle x _ (by unfold discSq; nlinarith [sq_nonneg (x 0), sq_nonneg (discHeight a ε x)])) (lipschitz_coord 1) hRL
    have ht : IsBL fun x : E3 => discHeight a ε x / √(discSq a ε x) :=
      isBL_div ha hRa (fun x => hle x _ (by unfold discSq; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])) (lipschitz_discHeight a ε) hRL
    refine lipschitz_of_coords fun i => ?_
    fin_cases i
    · obtain ⟨-, K, hK⟩ := (hs.mul h0).mul (hρ.mul hρ)
      refine ⟨K, ?_⟩
      convert hK using 2 with x
      refine (discField_apply a ε x).1.trans ?_
      have := (hRpos x).ne'
      field_simp
    · obtain ⟨-, K, hK⟩ := (hs.mul h1).mul (hρ.mul hρ)
      refine ⟨K, ?_⟩
      convert hK using 2 with x
      refine (discField_apply a ε x).2.1.trans ?_
      have := (hRpos x).ne'
      field_simp
    · obtain ⟨-, K, hK⟩ := ht.mul (hρ.mul hρ)
      refine ⟨K, ?_⟩
      convert hK using 2 with x
      refine (discField_apply a ε x).2.2.trans ?_
      have := (hRpos x).ne'
      field_simp
  · refine weakDiv_zero_of_divergence (discField_smooth ha hε).1 fun x => ?_
    set R := √(discSq a ε x) with hR
    set s := x 2 / √(x 2 ^ 2 + ε ^ 2) with hs
    set t := discHeight a ε x with ht
    have hR0 : 0 < R := hRpos x
    have hR2 : R ^ 2 = x 0 ^ 2 + x 1 ^ 2 + t ^ 2 := (discSq_facts ha x).2.2.2.2.2
    -- the derivative of `R⁻³`
    let e : Fin 3 → E3 := fun i => EuclideanSpace.single i 1
    have hRd := hasFDerivAt_sqrt_discSq (a := a) (ε := ε) ha hε x
    have hq : HasFDerivAt (fun x => (√(discSq a ε x) ^ 3)⁻¹) ((-3 * (R ^ 4)⁻¹) • (R⁻¹ • (x 0 • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) + x 1 • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) +
        (t * s) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)))) x := by
      have h1 : HasDerivAt (fun r : ℝ => (r ^ 3)⁻¹) (-3 * (R ^ 4)⁻¹) R := by
        have h2 := (hasDerivAt_pow 3 R).inv (pow_ne_zero 3 hR0.ne')
        convert h2 using 1
        field_simp
        norm_num
      have h4 := (show HasDerivAt (fun r : ℝ => (r ^ 3)⁻¹) (-3 * (R ^ 4)⁻¹) ((fun x => √(discSq a ε x)) x) from h1).comp_hasFDerivAt x hRd
      exact h4
    have hsd : HasFDerivAt (fun y : E3 => y 2 / √(y 2 ^ 2 + ε ^ 2)) (fderiv ℝ (fun y : E3 => y 2 / √(y 2 ^ 2 + ε ^ 2)) x) x :=
      ((contDiff_slope hε).differentiable (by simp) x).hasFDerivAt
    have hs0 : ∀ i : Fin 3, i ≠ 2 → fderiv ℝ (fun y : E3 => y 2 / √(y 2 ^ 2 + ε ^ 2)) x (e i) = 0 := by
      intro i hi
      have h1 : DifferentiableAt ℝ (fun z : ℝ => z / √(z ^ 2 + ε ^ 2)) ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ) x) := by
        refine DifferentiableAt.div differentiableAt_id ?_ (slope_facts hε _).1.ne'
        exact ((differentiableAt_id.pow 2).add_const _).sqrt (by positivity)
      have h2 := h1.hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
      have h3 : fderiv ℝ (fun y : E3 => y 2 / √(y 2 ^ 2 + ε ^ 2)) x = _ := h2.fderiv
      rw [h3]
      simp [e, hi.symm]
    have hx : ∀ i : Fin 3, HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).hasFDerivAt
    have f0 : fderiv ℝ (fun y => discField a ε y 0) x (e 0) = s * (R ^ 3)⁻¹ + s * x 0 * (-3 * (R ^ 4)⁻¹ * (R⁻¹ * x 0)) := by
      have h1 := (hsd.mul (hx 0)).mul hq
      have h2 : (fun y => discField a ε y 0) = fun y => y 2 / √(y 2 ^ 2 + ε ^ 2) * y 0 * (√(discSq a ε y) ^ 3)⁻¹ := by
        funext y
        rw [(discField_apply a ε y).1, div_eq_mul_inv]
      have h3 : HasFDerivAt (fun y : E3 => y 2 / √(y 2 ^ 2 + ε ^ 2) * y 0 * (√(discSq a ε y) ^ 3)⁻¹) _ x := h1
      rw [h2, h3.fderiv]
      have h4 := hs0 0 (by decide)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4, PiLp.proj_apply, Pi.mul_apply]
      simp [e, ← hs, ← hR]
      ring
    have f1 : fderiv ℝ (fun y => discField a ε y 1) x (e 1) = s * (R ^ 3)⁻¹ + s * x 1 * (-3 * (R ^ 4)⁻¹ * (R⁻¹ * x 1)) := by
      have h1 := (hsd.mul (hx 1)).mul hq
      have h2 : (fun y => discField a ε y 1) = fun y => y 2 / √(y 2 ^ 2 + ε ^ 2) * y 1 * (√(discSq a ε y) ^ 3)⁻¹ := by
        funext y
        rw [(discField_apply a ε y).2.1, div_eq_mul_inv]
      have h3 : HasFDerivAt (fun y : E3 => y 2 / √(y 2 ^ 2 + ε ^ 2) * y 1 * (√(discSq a ε y) ^ 3)⁻¹) _ x := h1
      rw [h2, h3.fderiv]
      have h4 := hs0 1 (by decide)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4, PiLp.proj_apply, Pi.mul_apply]
      simp [e, ← hs, ← hR]
      ring
    have f2 : fderiv ℝ (fun y => discField a ε y 2) x (e 2) = s * (R ^ 3)⁻¹ + t * (-3 * (R ^ 4)⁻¹ * (R⁻¹ * (t * s))) := by
      have h1 := (hasFDerivAt_discHeight (a := a) hε x).mul hq
      have h2 : (fun y => discField a ε y 2) = fun y => discHeight a ε y * (√(discSq a ε y) ^ 3)⁻¹ := by
        funext y
        rw [(discField_apply a ε y).2.2, div_eq_mul_inv]
      have h3 : HasFDerivAt (fun y : E3 => discHeight a ε y * (√(discSq a ε y) ^ 3)⁻¹) _ x := h1
      rw [h2, h3.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.proj_apply]
      simp [e, ← hs, ← hR, ← ht]
      ring
    rw [Fin.sum_univ_three]
    change fderiv ℝ (fun y => discField a ε y 0) x (e 0) + fderiv ℝ (fun y => discField a ε y 1) x (e 1) + fderiv ℝ (fun y => discField a ε y 2) x (e 2) = 0
    rw [f0, f1, f2]
    have h5 : x 0 ^ 2 + x 1 ^ 2 = R ^ 2 - t ^ 2 := by linarith
    field_simp
    linear_combination (-3 * s) * h5

/-- The integral over a plane. -/
theorem lintegral_plane {τ : ℝ} (hτ : 0 < τ) : ∫⁻ ξ : E2, ENNReal.ofReal (((‖ξ‖ ^ 2 + τ ^ 2) ^ 2)⁻¹) = ENNReal.ofReal (Real.pi / τ ^ 2) := by
  have h2 : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have hder : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => -(1 / 2) * (s ^ 2 + τ ^ 2)⁻¹) (s * ((s ^ 2 + τ ^ 2) ^ 2)⁻¹) s := by
    intro s _
    have h5 : 0 < s ^ 2 + τ ^ 2 := by positivity
    have h6 := ((((hasDerivAt_pow 2 s).add_const (τ ^ 2))).inv h5.ne').const_mul (-(1 / 2))
    convert h6 using 1
    field_simp
    simp [mul_comm]
  have hcont : ContinuousWithinAt (fun s : ℝ => -(1 / 2) * (s ^ 2 + τ ^ 2)⁻¹) (Ici 0) 0 := by
    refine Continuous.continuousWithinAt (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun s => by positivity))
  have hlim : Tendsto (fun s : ℝ => -(1 / 2) * (s ^ 2 + τ ^ 2)⁻¹) atTop (𝓝 0) := by
    have h7 : Tendsto (fun s : ℝ => s ^ 2 + τ ^ 2) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using h7.inv_tendsto_atTop.const_mul (-(1 / 2 : ℝ))
  have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ s * ((s ^ 2 + τ ^ 2) ^ 2)⁻¹ := fun s hs => mul_nonneg (le_of_lt hs) (by positivity)
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hder hnn hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hnn hlim
  have hI : Integrable fun ξ : E2 => ((‖ξ‖ ^ 2 + τ ^ 2) ^ 2)⁻¹ := by
    refine (integrable_fun_norm_addHaar (volume : Measure E2) (f := fun s => ((s ^ 2 + τ ^ 2) ^ 2)⁻¹)).2 ?_
    simpa using hint
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun ξ => by positivity)]
  congr 1
  rw [integral_fun_norm_addHaar (volume : Measure E2) (fun s => ((s ^ 2 + τ ^ 2) ^ 2)⁻¹), h2]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  rw [hval]
  simp
  ring

/-- The basic integral `∫ (x² + y² + t²)^(-2) ≤ 2 π / a`. -/
theorem integral_discSq_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    Integrable (fun x : E3 => ((discSq a ε x) ^ 2)⁻¹) ∧ ∫ x : E3, ((discSq a ε x) ^ 2)⁻¹ ≤ 2 * Real.pi / a := by
  have hcont : Continuous fun x : E3 => ((discSq a ε x) ^ 2)⁻¹ := by
    have h1 : Continuous (discSq a ε) := by
      have h2 := (contDiff_sqrt_discSq (a := a) ha hε).continuous.pow 2
      exact h2.congr fun x => (discSq_facts ha x).2.2.2.2.2
    exact (h1.pow 2).inv₀ fun x => pow_ne_zero 2 (discSq_facts ha x).2.2.1.ne'
  -- the line integral
  have hline : ∫⁻ z : ℝ, ENNReal.ofReal (Real.pi / (a + √(z ^ 2 + ε ^ 2)) ^ 2) ≤ ENNReal.ofReal (2 * Real.pi / a) := by
    have hder : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => -(a + s)⁻¹) (((a + s) ^ 2)⁻¹) s := by
      intro s hs
      have h5 : a + s ≠ 0 := by linarith [mem_Ioi.1 hs]
      have h6 := ((hasDerivAt_id s).const_add a).inv h5
      have h7 : HasDerivAt (fun s : ℝ => -(a + s)⁻¹) (-(-1 / (a + s) ^ 2)) s := h6.neg
      convert h7 using 1
      rw [neg_div, neg_neg, one_div]
    have hct : ContinuousWithinAt (fun s : ℝ => -(a + s)⁻¹) (Ici 0) 0 :=
      ((continuousAt_const.add continuousAt_id).inv₀ (by simpa using ha.ne')).neg.continuousWithinAt
    have hlim : Tendsto (fun s : ℝ => -(a + s)⁻¹) atTop (𝓝 0) := by
      have h7 : Tendsto (fun s : ℝ => a + s) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
      simpa using h7.inv_tendsto_atTop.neg
    have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ ((a + s) ^ 2)⁻¹ := fun s _ => by positivity
    have hint := integrableOn_Ioi_deriv_of_nonneg hct hder hnn hlim
    have hval := integral_Ioi_of_hasDerivAt_of_nonneg hct hder hnn hlim
    have hhalf : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.pi * ((a + s) ^ 2)⁻¹) = ENNReal.ofReal (Real.pi / a) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun s => by positivity), integral_const_mul, hval]
      simp [div_eq_mul_inv]
    have hle : ∀ z : ℝ, ENNReal.ofReal (Real.pi / (a + √(z ^ 2 + ε ^ 2)) ^ 2) ≤ ENNReal.ofReal (Real.pi * ((a + |z|) ^ 2)⁻¹) := by
      intro z
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_mul_inv]
      have h1 : |z| ≤ √(z ^ 2 + ε ^ 2) := (slope_facts hε z).2.2.2
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)) Real.pi_pos.le
    refine (lintegral_mono hle).trans ?_
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
    have e1 : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.pi * ((a + |z|) ^ 2)⁻¹) = ENNReal.ofReal (Real.pi / a) := by
      rw [← hhalf]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      rw [abs_of_pos (mem_Ioi.1 hz)]
    have e2 : ∫⁻ z in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (Real.pi * ((a + |z|) ^ 2)⁻¹) = ENNReal.ofReal (Real.pi / a) := by
      rw [compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm, ← e1]
      have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage (s := Ioi (0 : ℝ)) measurableSet_Ioi
        (f := fun z => ENNReal.ofReal (Real.pi * ((a + |z|) ^ 2)⁻¹)) (by fun_prop)
      rw [← h1]
      have h2 : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext z; simp
      rw [h2]
      simp
    rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have hL : ∫⁻ x : E3, ENNReal.ofReal (((discSq a ε x) ^ 2)⁻¹) ≤ ENNReal.ofReal (2 * Real.pi / a) := by
    refine le_trans (le_of_eq ?_) hline
    have hm : Measurable fun x : E3 => ENNReal.ofReal (((discSq a ε x) ^ 2)⁻¹) := hcont.measurable.ennreal_ofReal
    rw [← measurePreserving_overPoint.lintegral_comp hm, Measure.volume_eq_prod, lintegral_prod_symm' (fun p => ENNReal.ofReal (((discSq a ε (overPointME p)) ^ 2)⁻¹)) (hm.comp overPointME.measurable)]
    refine lintegral_congr fun z => ?_
    rw [← lintegral_plane (by have := Real.sqrt_nonneg (z ^ 2 + ε ^ 2); linarith : 0 < a + √(z ^ 2 + ε ^ 2))]
    refine lintegral_congr fun ξ => ?_
    have h1 : discSq a ε (overPointME (ξ, z)) = ‖ξ‖ ^ 2 + (a + √(z ^ 2 + ε ^ 2)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    rw [h1]
  have hnn : 0 ≤ᵐ[volume] fun x : E3 => ((discSq a ε x) ^ 2)⁻¹ := ae_of_all _ fun x => by positivity
  have hI : Integrable (fun x : E3 => ((discSq a ε x) ^ 2)⁻¹) :=
    (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable hnn).1 (hL.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hL

theorem discField_energy {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    MemLp (discField a ε) 2 volume ∧ ∫ x, ‖discField a ε x‖ ^ 2 ≤ 2 * Real.pi / a ∧ ∫ x, ‖fderiv ℝ (discPot a ε) x‖ ^ 2 ≤ 2 * Real.pi / a := by
  obtain ⟨hI, hle⟩ := integral_discSq_le ha hε
  have h1 : ∀ x : E3, ‖discField a ε x‖ ^ 2 ≤ ((discSq a ε x) ^ 2)⁻¹ := fun x => by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (discField_norm_le ha hε x).1 2
  have h2 : ∀ x : E3, ‖fderiv ℝ (discPot a ε) x‖ ^ 2 ≤ ((discSq a ε x) ^ 2)⁻¹ := fun x => by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (discField_norm_le ha hε x).2 2
  have hc := (discField_smooth ha hε).1.continuous
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
    refine hI.mono' (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact h1 x
  · exact (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hI (ae_of_all _ h1)).trans hle
  · exact (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hI (ae_of_all _ h2)).trans hle

theorem discPot_decay {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x, |discPot a ε x| ≤ C / (1 + ‖x‖) ∧ ‖fderiv ℝ (discPot a ε) x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
  let c : ℝ := 1 / a + 1
  have hc : 1 ≤ c := by
    have : 0 < 1 / a := by positivity
    simp only [c]
    linarith
  refine ⟨c ^ 2, fun x => ?_⟩
  obtain ⟨-, -, hd, hRa, hRx, hR2⟩ := discSq_facts (ε := ε) ha x
  set R := √(discSq a ε x) with hR
  have hR0 : 0 < R := ha.trans_le hRa
  have h1 : 1 + ‖x‖ ≤ c * R := by
    have h2 : 1 ≤ 1 / a * R := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha]
      linarith
    simp only [c]
    linarith
  have hx : 0 < 1 + ‖x‖ := by positivity
  constructor
  · have h3 : discPot a ε x = R⁻¹ := rfl
    rw [h3, abs_of_pos (by positivity), le_div_iff₀ hx, inv_mul_le_iff₀ hR0]
    calc 1 + ‖x‖ ≤ c * R := h1
      _ ≤ R * c ^ 2 := by nlinarith
  · refine (discField_norm_le ha hε x).2.trans ?_
    rw [← hR2, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc (1 + ‖x‖) ^ 2 ≤ (c * R) ^ 2 := pow_le_pow_left₀ hx.le h1 2
      _ = R ^ 2 * c ^ 2 := by ring

end MagneticThreshold

end
