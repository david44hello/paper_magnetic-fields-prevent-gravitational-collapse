/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.FilAField
public import MagneticThreshold.Proofs.SmoothInverse

/-! # The squeezed bundle of a filament -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- `√(x₂² + r²)`, its size and the height. -/
theorem filHeight_facts {r : ℝ} (hr : 0 < r) (x : E2) : 0 < √(x 1 ^ 2 + r ^ 2) ∧ |x 1| ≤ √(x 1 ^ 2 + r ^ 2) ∧ 0 < filHeight r x ∧ |x 1| ≤ filHeight r x ∧
    x 1 ^ 2 + r ^ 2 ≤ filHeight r x ^ 2 ∧ √(x 1 ^ 2 + r ^ 2) ^ 2 = x 1 ^ 2 + r ^ 2 := by
  have h1 : 0 < x 1 ^ 2 + r ^ 2 := by positivity
  have h2 : 0 < √(x 1 ^ 2 + r ^ 2) := Real.sqrt_pos.2 h1
  have h3 : √(x 1 ^ 2 + r ^ 2) ^ 2 = x 1 ^ 2 + r ^ 2 := Real.sq_sqrt h1.le
  have h4 : |x 1| ≤ √(x 1 ^ 2 + r ^ 2) := Real.abs_le_sqrt (by nlinarith)
  refine ⟨h2, h4, ?_, ?_, ?_, h3⟩
  · unfold filHeight
    positivity
  · unfold filHeight
    linarith
  · unfold filHeight
    nlinarith

theorem hasFDerivAt_filHeight {r : ℝ} (hr : 0 < r) (x : E2) :
    HasFDerivAt (filHeight r) ((x 1 / √(x 1 ^ 2 + r ^ 2)) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)) x := by
  have h1 : 0 < x 1 ^ 2 + r ^ 2 := by positivity
  have h : HasDerivAt (fun z : ℝ => r + √(z ^ 2 + r ^ 2)) (x 1 / √(x 1 ^ 2 + r ^ 2)) (x 1) := by
    have h2 := (((hasDerivAt_pow 2 (x 1)).add_const (r ^ 2)).sqrt h1.ne').const_add r
    convert h2 using 1
    field_simp
    simp [mul_comm]
  have h3 : HasDerivAt (fun z : ℝ => r + √(z ^ 2 + r ^ 2)) (x 1 / √(x 1 ^ 2 + r ^ 2)) ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ) x) := h
  have h4 := h3.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  exact h4

/-- The inner flux function `(L / π) arctan (x₁ / t)`. -/
def filInner (L r : ℝ) (x : E2) : ℝ := L / Real.pi * Real.arctan (x 0 / filHeight r x)

theorem hasFDerivAt_filInner {L r : ℝ} (hr : 0 < r) (x : E2) :
    HasFDerivAt (filInner L r) ((L / Real.pi / (x 0 ^ 2 + filHeight r x ^ 2)) •
      (filHeight r x • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) - (x 0 * (x 1 / √(x 1 ^ 2 + r ^ 2))) • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ))) x := by
  have ht := (filHeight_facts hr x).2.2.1
  have h0 : HasFDerivAt (fun y : E2 => y 0) (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasDerivAt_inv ht.ne').comp_hasFDerivAt x (hasFDerivAt_filHeight hr x)
  have h2 := ((h0.mul h1).arctan).const_mul (L / Real.pi)
  have h3 : filInner L r = fun y => L / Real.pi * Real.arctan (((fun y : E2 => y 0) * (Inv.inv ∘ filHeight r)) y) := by
    funext y
    simp [filInner, div_eq_mul_inv]
  rw [h3]
  convert h2 using 1
  ext v
  have hd : 0 < x 0 ^ 2 + filHeight r x ^ 2 := by positivity
  have hd' : 0 < filHeight r x ^ 2 + x 0 ^ 2 := by positivity
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
  field_simp
  ring

theorem normSq_E2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The derivative of the flux function. -/
theorem fderiv_filPsi {B₀ L r : ℝ} (hr : 0 < r) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (x v : E2) :
    fderiv ℝ (filPsi B₀ L r χ) x v = (1 - χ (‖x‖ ^ 2)) * (L / Real.pi / (x 0 ^ 2 + filHeight r x ^ 2) * (filHeight r x * v 0 - x 0 * (x 1 / √(x 1 ^ 2 + r ^ 2)) * v 1)) +
      χ (‖x‖ ^ 2) * (B₀ * v 0) + deriv χ (‖x‖ ^ 2) * (2 * ⟪x, v⟫) * (B₀ * x 0 - filInner L r x) := by
  have h0 : HasFDerivAt (fun y : E2 => y 0) (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) x := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt
  have hN : HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hc : HasFDerivAt (fun y : E2 => χ (‖y‖ ^ 2)) (deriv χ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
    ((hχ.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x hN
  have h := ((hc.const_sub 1).mul (hasFDerivAt_filInner (L := L) hr x)).add (hc.mul (h0.const_mul B₀))
  have h1 : filPsi B₀ L r χ = (fun y : E2 => 1 - χ (‖y‖ ^ 2)) * filInner L r + (fun y : E2 => χ (‖y‖ ^ 2)) * fun y => B₀ * y 0 := by
    funext y
    simp [filPsi, filInner]
  rw [h1, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, smul_eq_mul, innerSL_apply_apply,
    PiLp.proj_apply, nsmul_eq_mul]
  push_cast
  ring

theorem contDiff_filPsi {B₀ L r : ℝ} (hr : 0 < r) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (filPsi B₀ L r χ) := by
  have h0 : ContDiff ℝ ∞ fun y : E2 => y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun y : E2 => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ ∞ fun y : E2 => χ (‖y‖ ^ 2) := hχ.comp (contDiff_norm_sq ℝ)
  have ht : ContDiff ℝ ∞ (filHeight r) := contDiff_const.add (((h1.pow 2).add contDiff_const).sqrt fun x => by positivity)
  have hP : ContDiff ℝ ∞ fun y : E2 => L / Real.pi * Real.arctan (y 0 / filHeight r y) :=
    contDiff_const.mul (Real.contDiff_arctan.comp (h0.div ht fun x => (filHeight_facts hr x).2.2.1.ne'))
  exact ((contDiff_const.sub hN).mul hP).add (hN.mul (contDiff_const.mul h0))

theorem switch_range {δ : ℝ} (hδ : 0 < δ) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (s : ℝ) : 0 ≤ χ s ∧ χ s ≤ 1 ∧ 0 ≤ deriv χ s ∧ (s < (2 * δ) ^ 2 → deriv χ s = 0) := by
  refine ⟨?_, ?_, hχ.mono.deriv_nonneg, fun hs => ?_⟩
  · rcases le_total s ((2 * δ) ^ 2) with h | h
    · rw [hχ.zero s h]
    · rw [← hχ.zero _ le_rfl]
      exact hχ.mono h
  · rcases le_total ((3 * δ) ^ 2) s with h | h
    · rw [hχ.one s h]
    · rw [← hχ.one _ le_rfl]
      exact hχ.mono h
  · have h : χ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with z hz
      exact hχ.zero z hz.le
    rw [h.deriv_eq, deriv_const]

/-- The inner flux function is at most `L |x₁| / |x|`. -/
theorem abs_filInner_mul_le {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (x : E2) : |filInner L r x| * ‖x‖ ≤ L * |x 0| := by
  obtain ⟨-, -, ht, htx, -, -⟩ := filHeight_facts hr x
  have hpi := Real.pi_pos
  have key : |Real.arctan (x 0 / filHeight r x)| * ‖x‖ ≤ Real.pi * |x 0| := by
    have hN := normSq_E2 x
    rcases le_total ‖x‖ (2 * |x 0|) with h | h
    · have h1 : |Real.arctan (x 0 / filHeight r x)| ≤ Real.pi / 2 := abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      calc |Real.arctan (x 0 / filHeight r x)| * ‖x‖ ≤ Real.pi / 2 * (2 * |x 0|) := mul_le_mul h1 h (norm_nonneg _) (by positivity)
        _ = Real.pi * |x 0| := by ring
    · have h1 : |Real.arctan (x 0 / filHeight r x)| ≤ |x 0| / filHeight r x := by
        have h2 : |Real.arctan (x 0 / filHeight r x)| ≤ |x 0 / filHeight r x| := by
          rcases le_total 0 (x 0 / filHeight r x) with h3 | h3
          · rw [abs_of_nonneg h3, abs_of_nonneg (Real.arctan_nonneg.2 h3)]
            exact Real.arctan_le_self h3
          · rw [abs_of_nonpos h3, ← abs_neg, ← Real.arctan_neg, abs_of_nonneg (Real.arctan_nonneg.2 (by linarith))]
            exact Real.arctan_le_self (by linarith)
        rwa [abs_div, abs_of_pos ht] at h2
      have h3 : ‖x‖ ≤ 2 * |x 1| := by
        have h4 : (2 * |x 0|) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (two_ne_zero)).1 ?_
        rw [mul_pow, sq_abs] at h4 ⊢
        nlinarith
      have h5 : ‖x‖ ≤ 2 * filHeight r x := by linarith
      calc |Real.arctan (x 0 / filHeight r x)| * ‖x‖ ≤ |x 0| / filHeight r x * (2 * filHeight r x) := mul_le_mul h1 h5 (norm_nonneg _) (by positivity)
        _ = 2 * |x 0| := by field_simp
        _ ≤ Real.pi * |x 0| := mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg _)
  rw [filInner, abs_mul, abs_of_pos (by positivity : 0 < L / Real.pi)]
  calc L / Real.pi * |Real.arctan (x 0 / filHeight r x)| * ‖x‖ = L / Real.pi * (|Real.arctan (x 0 / filHeight r x)| * ‖x‖) := by ring
    _ ≤ L / Real.pi * (Real.pi * |x 0|) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = L * |x 0| := by field_simp

theorem abs_filInner_le {B₀ L r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r) {x : E2} (hx : 2 * (L / (2 * B₀)) ≤ ‖x‖) : |filInner L r x| ≤ B₀ * |x 0| := by
  have h1 := abs_filInner_mul_le hL hr x
  have h2 : 0 < L / B₀ := by positivity
  have h3 : L / B₀ ≤ ‖x‖ := by
    refine le_trans (le_of_eq ?_) hx
    field_simp
  have h4 : |filInner L r x| * (L / B₀) ≤ L * |x 0| := (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans h1
  rw [mul_div_assoc', div_le_iff₀ hB₀] at h4
  have h5 : L * |filInner L r x| ≤ L * (B₀ * |x 0|) := by linarith
  exact le_of_mul_le_mul_left h5 hL

/-- The flux function is smooth, increases along the first axis, and is that of the uniform field far away. -/
theorem filPsi_facts {B₀ L r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r) {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) :
    ContDiff ℝ ∞ (filPsi B₀ L r χ) ∧ (∀ x, 0 < fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 0 1)) ∧
      ∀ x, 3 * (L / (2 * B₀)) ≤ ‖x‖ → filPsi B₀ L r χ x = B₀ * x 0 := by
  have hδ : 0 < L / (2 * B₀) := by positivity
  refine ⟨contDiff_filPsi hr hχ.smooth, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c0, c1, c2, c3⟩ := switch_range hδ hχ (‖x‖ ^ 2)
    have ht := (filHeight_facts hr x).2.2.1
    rw [fderiv_filPsi hr hχ.smooth]
    have e0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) 0 = 1 := by simp
    have e1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2) 1 = 0 := by simp
    have e2 : ⟪x, (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : E2)⟫ = x 0 := by simp [EuclideanSpace.inner_single_right]
    rw [e0, e1, e2]
    have hpos : 0 < L / Real.pi / (x 0 ^ 2 + filHeight r x ^ 2) * (filHeight r x * 1 - x 0 * (x 1 / √(x 1 ^ 2 + r ^ 2)) * 0) := by
      rw [mul_one, mul_zero, sub_zero]
      have := Real.pi_pos
      positivity
    have h3 : 0 ≤ deriv χ (‖x‖ ^ 2) * (2 * x 0) * (B₀ * x 0 - filInner L r x) := by
      rcases lt_or_ge (‖x‖ ^ 2) ((2 * (L / (2 * B₀))) ^ 2) with h | h
      · rw [c3 h]
        simp
      · have h4 : 2 * (L / (2 * B₀)) ≤ ‖x‖ := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h
        have h5 := abs_filInner_le hB₀ hL hr h4
        have h6 : x 0 * filInner L r x ≤ B₀ * x 0 ^ 2 := by
          calc x 0 * filInner L r x ≤ |x 0| * |filInner L r x| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ |x 0| * (B₀ * |x 0|) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
            _ = B₀ * x 0 ^ 2 := by rw [← sq_abs (x 0)]; ring
        have h7 : 0 ≤ x 0 * (B₀ * x 0 - filInner L r x) := by nlinarith
        have h8 : deriv χ (‖x‖ ^ 2) * (2 * x 0) * (B₀ * x 0 - filInner L r x) = 2 * deriv χ (‖x‖ ^ 2) * (x 0 * (B₀ * x 0 - filInner L r x)) := by ring
        rw [h8]
        positivity
    rcases c1.eq_or_lt with h | h
    · rw [h]
      linarith [hB₀]
    · have h9 := mul_pos (sub_pos.2 h) hpos
      have h10 : 0 ≤ χ (‖x‖ ^ 2) * (B₀ * 1) := by positivity
      linarith
  · have h1 : χ (‖x‖ ^ 2) = 1 := hχ.one _ (pow_le_pow_left₀ (by positivity) hx 2)
    simp [filPsi, h1]

theorem filField_eq {B₀ L r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r) {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) {x : E2} (hx : 3 * (L / (2 * B₀)) < ‖x‖) :
    filField B₀ L r χ x = B₀ • ey := by
  have h1 : filPsi B₀ L r χ =ᶠ[𝓝 x] fun y => (B₀ • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)) y := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact (filPsi_facts hB₀ hL hr hχ).2.2 y hy.le
  have h2 : fderiv ℝ (filPsi B₀ L r χ) x = B₀ • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) := by
    rw [h1.fderiv_eq]
    exact (B₀ • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)).fderiv
  ext i
  fin_cases i <;> simp [filField, h2, ey]

theorem continuous_filField {B₀ L r : ℝ} (hr : 0 < r) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : Continuous (filField B₀ L r χ) := by
  have h : Continuous (fderiv ℝ (filPsi B₀ L r χ)) := (contDiff_filPsi hr hχ).continuous_fderiv (by simp)
  have h1 : Continuous fun x => (![-fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 1 1), fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 0 1)] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (h.clm_apply continuous_const).neg
    · exact h.clm_apply continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h1

/-- The map to label and height is the inverse of a smooth deformation, and the squeezed field is the image of the uniform field. -/
theorem filMap_deformation {B₀ L r : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) (hr : 0 < r) (m : ℝ) {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) :
    ∃ X : E2 → E2, ContDiff ℝ ∞ X ∧ IsDeformation X (filMap B₀ L m r χ) ∧ CarriesField X (fun _ => B₀ • ey) (filField B₀ L r χ) ∧
      (∀ y, (fderiv ℝ X y).det = B₀ / filField B₀ L r χ (X y) 1) ∧ MemLp (fun x => filField B₀ L r χ x - B₀ • ey) 2 volume := by
  obtain ⟨hψ, hψpos, hψout⟩ := filPsi_facts hB₀ hL hr hχ
  let ψ := filPsi B₀ L r χ
  let Y := filMap B₀ L m r χ
  have hδ : 0 < L / (2 * B₀) := by positivity
  have hY0 : ∀ x, Y x 0 = (m + ψ x) / B₀ := fun x => rfl
  have hY1 : ∀ x, Y x 1 = x 1 := fun x => rfl
  have hY : ContDiff ℝ ∞ Y := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_const.add hψ).div_const B₀
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  have hD0 : ∀ x v, fderiv ℝ Y x v 0 = fderiv ℝ ψ x v / B₀ := by
    intro x v
    rw [fderiv_coord (hYd x)]
    have h1 : HasFDerivAt (fun y => (m + ψ y) / B₀) (B₀⁻¹ • fderiv ℝ ψ x) x := by
      have h2 := ((hψ.differentiable (by simp) x).hasFDerivAt.const_add m).const_mul B₀⁻¹
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [ψ]
      ring
    have h3 : (fun y => Y y 0) = fun y => (m + ψ y) / B₀ := rfl
    rw [h3, h1.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hD1 : ∀ x v, fderiv ℝ Y x v 1 = v 1 := by
    intro x v
    rw [fderiv_coord (hYd x)]
    have h3 : (fun y => Y y 1) = (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) := rfl
    rw [h3, ContinuousLinearMap.fderiv]
    rfl
  have hdet : ∀ x, (fderiv ℝ Y x).det = fderiv ℝ ψ x (EuclideanSpace.single 0 1) / B₀ := by
    intro x
    have h1 := FilA.det_mul_coord (fderiv ℝ Y x) (EuclideanSpace.single 0 1)
    rw [hD0, hD1, hD1] at h1
    simpa [ey] using h1
  have hdet' : ∀ x, 0 < (fderiv ℝ Y x).det := fun x => by
    rw [hdet]
    exact div_pos (hψpos x) hB₀
  have hbij : Function.Bijective Y := by
    -- on each horizontal line the flux function is a bijection
    have hline : ∀ b : ℝ, StrictMono (fun a : ℝ => ψ !₂[a, b]) ∧ Continuous (fun a : ℝ => ψ !₂[a, b]) := by
      intro b
      have h1 : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (!₂[a, b] : E2)) (EuclideanSpace.single 0 1) a := by
        intro a
        have h2 : (fun a : ℝ => (!₂[a, b] : E2)) = fun a => a • (EuclideanSpace.single 0 1 : E2) + b • (EuclideanSpace.single 1 1 : E2) := by
          funext a
          ext i
          fin_cases i <;> simp
        rw [h2]
        simpa using ((hasDerivAt_id a).smul_const (EuclideanSpace.single 0 1 : E2)).add_const (b • (EuclideanSpace.single 1 1 : E2))
      have h2 : ∀ a : ℝ, HasDerivAt (fun a : ℝ => ψ !₂[a, b]) (fderiv ℝ ψ !₂[a, b] (EuclideanSpace.single 0 1)) a := fun a =>
        (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a (h1 a)
      refine ⟨strictMono_of_deriv_pos fun a => ?_, continuous_iff_continuousAt.2 fun a => (h2 a).continuousAt⟩
      rw [(h2 a).deriv]
      exact hψpos _
    have hfar : ∀ a b : ℝ, 3 * (L / (2 * B₀)) ≤ |a| → ψ !₂[a, b] = B₀ * a := by
      intro a b ha
      refine hψout _ (ha.trans ?_)
      have h1 := normSq_E2 !₂[a, b]
      refine Real.abs_le_sqrt ?_ |>.trans (le_of_eq (Real.sqrt_sq (norm_nonneg (!₂[a, b] : E2))))
      rw [h1]
      simp
      positivity
    constructor
    · intro x y hxy
      have h1 : x 1 = y 1 := by rw [← hY1 x, ← hY1 y, hxy]
      have h0 : ψ x = ψ y := by
        have h2 : Y x 0 = Y y 0 := by rw [hxy]
        rw [hY0, hY0, div_left_inj' hB₀.ne'] at h2
        linarith
      have hx : x = !₂[x 0, x 1] := by ext i; fin_cases i <;> rfl
      have hy : y = !₂[y 0, x 1] := by ext i; fin_cases i <;> simp [h1]
      rw [hx, hy] at h0
      have h3 := (hline (x 1)).1.injective h0
      rw [hx, hy, h3]
    · intro y
      have hsurj : Function.Surjective fun a : ℝ => ψ !₂[a, y 1] := by
        refine (hline (y 1)).2.surjective ?_ ?_
        · refine (tendsto_id.const_mul_atTop hB₀).congr' ?_
          filter_upwards [eventually_ge_atTop (3 * (L / (2 * B₀)))] with a ha
          exact (hfar a _ (ha.trans (le_abs_self _))).symm
        · refine (tendsto_id.const_mul_atBot hB₀).congr' ?_
          filter_upwards [eventually_le_atBot (-(3 * (L / (2 * B₀))))] with a ha
          exact (hfar a _ (by rw [abs_of_nonpos (by linarith)]; linarith)).symm
      obtain ⟨a, ha⟩ := hsurj (B₀ * y 0 - m)
      refine ⟨!₂[a, y 1], ?_⟩
      ext i
      fin_cases i
      · change (m + ψ !₂[a, y 1]) / B₀ = y 0
        simp only at ha
        rw [ha]
        field_simp
        ring
      · rfl
  have hout : ∀ x, 3 * (L / (2 * B₀)) ≤ ‖x‖ → Y x = x + !₂[m / B₀, 0] := by
    intro x hx
    ext i
    fin_cases i
    · change (m + ψ x) / B₀ = x 0 + m / B₀
      rw [show ψ x = B₀ * x 0 from hψout x hx]
      field_simp
      ring
    · change x 1 = x 1 + 0
      ring
  obtain ⟨X, hX, hdef, hd, hinv⟩ := exists_deformation hY hbij hdet' hout
  have hdX : ∀ y, (fderiv ℝ X y).det = B₀ / filField B₀ L r χ (X y) 1 := by
    intro y
    have h1 := hd y
    rw [hdet] at h1
    have h2 : filField B₀ L r χ (X y) 1 = fderiv ℝ ψ (X y) (EuclideanSpace.single 0 1) := rfl
    have h3 := hψpos (X y)
    rw [h2, eq_div_iff h3.ne']
    field_simp at h1
    exact h1
  refine ⟨X, hX, hdef, ae_of_all _ fun y => ?_, hdX, ?_⟩
  · have h2 : fderiv ℝ Y (X y) (filField B₀ L r χ (X y)) = (fderiv ℝ Y (X y)).det • (B₀ • ey) := by
      have h3 : filField B₀ L r χ (X y) = (-fderiv ℝ ψ (X y) (EuclideanSpace.single 1 1)) • (EuclideanSpace.single 0 1 : E2) +
          (fderiv ℝ ψ (X y) (EuclideanSpace.single 0 1)) • (EuclideanSpace.single 1 1 : E2) := by
        ext i
        fin_cases i <;> simp [filField, ψ]
      ext i
      fin_cases i
      · change fderiv ℝ Y (X y) (filField B₀ L r χ (X y)) 0 = _
        rw [hD0, h3, map_add, map_smul, map_smul]
        simp [ey]
        left
        ring
      · change fderiv ℝ Y (X y) (filField B₀ L r χ (X y)) 1 = _
        rw [hD1, hdet]
        simp [ey, filField, ψ, hB₀.ne']
    have h4 := hinv y (filField B₀ L r χ (X y))
    rw [h2, map_smul] at h4
    rw [← h4]
    congr 1
    have h5 := hd y
    exact (eq_inv_of_mul_eq_one_right h5)
  · refine ((continuous_filField hr hχ.smooth).sub continuous_const).memLp_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (3 * (L / (2 * B₀)))) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [Pi.sub_apply, filField_eq hB₀ hL hr hχ hx, sub_self]

theorem integral_inv_sq_add {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun x : E2 => 1 / (‖x‖ ^ 2 + r ^ 2)) (Metric.ball 0 a) ∧
      ∫ x in Metric.ball (0 : E2) a, 1 / (‖x‖ ^ 2 + r ^ 2) = Real.pi * (Real.log (a ^ 2 + r ^ 2) - Real.log (r ^ 2)) := by
  have hc : Continuous fun x : E2 => 1 / (‖x‖ ^ 2 + r ^ 2) := by
    refine continuous_const.div (by fun_prop) fun x => by positivity
  have hint : IntegrableOn (fun x : E2 => 1 / (‖x‖ ^ 2 + r ^ 2)) (Metric.ball 0 a) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) a)).mono_set Metric.ball_subset_closedBall
  refine ⟨hint, ?_⟩
  let f : ℝ → ℝ := (Iio a).indicator fun s => 1 / (s ^ 2 + r ^ 2)
  have h1 : ∫ x in Metric.ball (0 : E2) a, 1 / (‖x‖ ^ 2 + r ^ 2) = ∫ x : E2, f ‖x‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : ‖x‖ < a <;> simp [f, hx]
  have h2 : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have h3 : ∫ s in Ioi (0 : ℝ), s ^ (2 - 1) • f s = ∫ s in (0 : ℝ)..a, s / (s ^ 2 + r ^ 2) := by
    rw [intervalIntegral.integral_of_le ha.le, ← integral_Ioc_eq_integral_Ioo.symm, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : 0 < s <;> by_cases hs' : s < a <;> simp [f, hs, hs', div_eq_mul_inv]
  have h4 : ∫ s in (0 : ℝ)..a, s / (s ^ 2 + r ^ 2) = 1 / 2 * Real.log (a ^ 2 + r ^ 2) - 1 / 2 * Real.log (0 ^ 2 + r ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => 1 / 2 * Real.log (s ^ 2 + r ^ 2)) (fun s _ => ?_) ?_
    · have h5 : 0 < s ^ 2 + r ^ 2 := by positivity
      have h6 := (((hasDerivAt_pow 2 s).add_const (r ^ 2)).log h5.ne').const_mul (1 / 2)
      convert h6 using 1
      field_simp
      simp [mul_comm]
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_id.div (by fun_prop) fun s => by positivity
  rw [h1, integral_fun_norm_addHaar, h2]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [h3, h4]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring_nf

theorem squeezed_gradient_bound {c d p0 p1 x0 x1 w B₀ D δ A0 A1 : ℝ} (hA0 : A0 = (1 - c) * p0 + c * B₀ + d * (2 * x0) * w) (hA1 : A1 = (1 - c) * p1 + d * (2 * x1) * w)
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (a0 : |p0| ≤ B₀) (a1 : |p1| ≤ B₀) (b0 : |x0| ≤ 3 * δ) (b1 : |x1| ≤ 3 * δ) (hw : |w| ≤ 6 * B₀ * δ) (hd : |d| ≤ D) (hB₀ : 0 < B₀) :
    A1 ^ 2 + (A0 - B₀) ^ 2 ≤ (2 * B₀ + D * (6 * δ) * (6 * B₀ * δ)) ^ 2 + ((2 * B₀ + D * (6 * δ) * (6 * B₀ * δ)) + B₀) ^ 2 := by
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans hd
  have hδ₀ : 0 ≤ δ := by linarith [abs_nonneg x0]
  have hthird : ∀ y : ℝ, |y| ≤ 3 * δ → |d * (2 * y) * w| ≤ D * (6 * δ) * (6 * B₀ * δ) := by
    intro y hy
    rw [abs_mul, abs_mul]
    have h8 : |2 * y| ≤ 6 * δ := by
      rw [abs_mul, abs_two]
      linarith
    exact mul_le_mul (mul_le_mul hd h8 (abs_nonneg _) hD₀) hw (abs_nonneg _) (by positivity)
  have h1c : |1 - c| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have h2c : |c| ≤ 1 := by rwa [abs_of_nonneg c0]
  have hq0 : |A0| ≤ 2 * B₀ + D * (6 * δ) * (6 * B₀ * δ) := by
    rw [hA0]
    refine (abs_add_three _ _ _).trans ?_
    have h9 : |(1 - c) * p0| ≤ 1 * B₀ := by
      rw [abs_mul]
      exact mul_le_mul h1c a0 (abs_nonneg _) zero_le_one
    have h10 : |c * B₀| ≤ 1 * B₀ := by
      rw [abs_mul, abs_of_pos hB₀]
      exact mul_le_mul_of_nonneg_right h2c hB₀.le
    linarith [hthird x0 b0]
  have hq1 : |A1| ≤ 2 * B₀ + D * (6 * δ) * (6 * B₀ * δ) := by
    rw [hA1]
    refine (abs_add_le _ _).trans ?_
    have h9 : |(1 - c) * p1| ≤ 1 * B₀ := by
      rw [abs_mul]
      exact mul_le_mul h1c a1 (abs_nonneg _) zero_le_one
    linarith [hthird x1 b1]
  refine add_le_add (sq_le_sq' (abs_le.1 hq1).1 (abs_le.1 hq1).2) (sq_le_sq' ?_ ?_) <;> linarith [(abs_le.1 hq0).1, (abs_le.1 hq0).2]

set_option maxHeartbeats 1600000 in
/-- The energy of the squeezed field grows like `L² / (4 π²)` times the logarithm of `1 / r`. -/
theorem filField_energy {B₀ L : ℝ} (hB₀ : 0 < B₀) (hL : 0 < L) {χ : ℝ → ℝ} (hχ : IsSwitch (L / (2 * B₀)) χ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
      magEnergy (fun x => filField B₀ L r χ x - B₀ • ey) ≤ L ^ 2 / (4 * Real.pi ^ 2) * Real.log (1 / r) + C := by
  let δ : ℝ := L / (2 * B₀)
  have hδ : 0 < δ := by positivity
  have hLδ : L = 2 * B₀ * δ := by
    simp only [δ]
    field_simp
  have hpi := Real.pi_pos
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (3 * δ) ^ 2)).exists_bound_of_continuousOn (hχ.smooth.continuous_deriv (by simp)).continuousOn
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, by positivity⟩)
  let Q : ℝ := 2 * B₀ + D * (6 * δ) * (6 * B₀ * δ)
  have hQ : 0 ≤ Q := by positivity
  let C₂ : ℝ := B₀ ^ 2 + (Q ^ 2 + (Q + B₀) ^ 2)
  let a : ℝ := 3 * δ
  have ha : 0 < a := by positivity
  let V : ℝ := (volume : Measure E2).real (Metric.ball 0 a)
  refine ⟨1 / (8 * Real.pi) * ((L / Real.pi) ^ 2 * (Real.pi * Real.log (a ^ 2 + 1)) + C₂ * V), fun r hr hr1 => ?_⟩
  have hpt : ∀ x : E2, ‖filField B₀ L r χ x - B₀ • ey‖ ^ 2 ≤ (Metric.closedBall (0 : E2) a).indicator (fun x => (L / Real.pi) ^ 2 * (1 / (‖x‖ ^ 2 + r ^ 2)) + C₂) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : E2) a
    · rw [indicator_of_mem hx]
      have hxa : ‖x‖ ≤ a := by simpa using hx
      obtain ⟨g1, g2, ht, -, ht2, g3⟩ := filHeight_facts hr x
      obtain ⟨c0, c1, c2, c3⟩ := switch_range hδ hχ (‖x‖ ^ 2)
      let s : ℝ := x 1 / √(x 1 ^ 2 + r ^ 2)
      have hs : s ^ 2 ≤ 1 := by
        simp only [s]
        rw [div_pow, g3, div_le_one (by positivity)]
        nlinarith
      let q : ℝ := L / Real.pi / (x 0 ^ 2 + filHeight r x ^ 2)
      let p0 : ℝ := q * filHeight r x
      let p1 : ℝ := -(q * (x 0 * s))
      let w : ℝ := B₀ * x 0 - filInner L r x
      have hd0 : fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 0 1) = (1 - χ (‖x‖ ^ 2)) * p0 + χ (‖x‖ ^ 2) * B₀ + deriv χ (‖x‖ ^ 2) * (2 * x 0) * w := by
        rw [fderiv_filPsi hr hχ.smooth]
        simp [EuclideanSpace.inner_single_right, p0, q, w]
      have hd1 : fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 1 1) = (1 - χ (‖x‖ ^ 2)) * p1 + deriv χ (‖x‖ ^ 2) * (2 * x 1) * w := by
        rw [fderiv_filPsi hr hχ.smooth]
        simp [EuclideanSpace.inner_single_right, p1, q, w, s]
      have hnorm : ‖filField B₀ L r χ x - B₀ • ey‖ ^ 2 = (fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 1 1)) ^ 2 +
          (fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 0 1) - B₀) ^ 2 := by
        rw [normSq_E2]
        simp [filField, ey]
      have hden : 0 < x 0 ^ 2 + filHeight r x ^ 2 := by positivity
      have hp : p0 ^ 2 + p1 ^ 2 ≤ (L / Real.pi) ^ 2 * (1 / (‖x‖ ^ 2 + r ^ 2)) := by
        have h1 : p0 ^ 2 + p1 ^ 2 ≤ q ^ 2 * (x 0 ^ 2 + filHeight r x ^ 2) := by
          have h2 : p0 ^ 2 + p1 ^ 2 = q ^ 2 * (filHeight r x ^ 2 + x 0 ^ 2 * s ^ 2) := by simp only [p0, p1]; ring
          rw [h2]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (x 0))]
        have h3 : q ^ 2 * (x 0 ^ 2 + filHeight r x ^ 2) = (L / Real.pi) ^ 2 * (1 / (x 0 ^ 2 + filHeight r x ^ 2)) := by
          simp only [q]
          field_simp
        rw [h3] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (sq_nonneg _))
        rw [normSq_E2]
        linarith
      have hp0 : 0 ≤ p0 := by positivity
      rw [hnorm]
      rcases lt_or_ge (‖x‖ ^ 2) ((2 * δ) ^ 2) with h | h
      · have h1 : χ (‖x‖ ^ 2) = 0 := hχ.zero _ h.le
        rw [hd0, hd1, c3 h, h1]
        have h2 : 0 ≤ Q ^ 2 + (Q + B₀) ^ 2 := by positivity
        simp only [C₂]
        nlinarith [mul_nonneg hB₀.le hp0]
      · have h4 : 2 * δ ≤ ‖x‖ := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h
        have h5 : p0 ^ 2 + p1 ^ 2 ≤ B₀ ^ 2 := by
          refine hp.trans ?_
          have h6 : 1 / (‖x‖ ^ 2 + r ^ 2) ≤ 1 / (2 * δ) ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg r])
          calc (L / Real.pi) ^ 2 * (1 / (‖x‖ ^ 2 + r ^ 2)) ≤ (L / Real.pi) ^ 2 * (1 / (2 * δ) ^ 2) := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
            _ = B₀ ^ 2 / Real.pi ^ 2 := by
                rw [hLδ]
                field_simp
            _ ≤ B₀ ^ 2 := div_le_self (sq_nonneg _) (by nlinarith [Real.pi_gt_three])
        have a0 : |p0| ≤ B₀ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p1]) hB₀.le
        have a1 : |p1| ≤ B₀ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p0]) hB₀.le
        have b0 : ∀ i : Fin 2, |x i| ≤ 3 * δ := fun i => (show |x i| ≤ ‖x‖ from PiLp.norm_apply_le x i).trans hxa
        have hw : |w| ≤ 6 * B₀ * δ := by
          have h7 := abs_filInner_le hB₀ hL hr (x := x) h4
          calc |w| ≤ |B₀ * x 0| + |filInner L r x| := abs_sub _ _
            _ ≤ B₀ * |x 0| + B₀ * |x 0| := by
                rw [abs_mul, abs_of_pos hB₀]
                linarith
            _ ≤ 6 * B₀ * δ := by nlinarith [b0 0]
        have hDx : |deriv χ (‖x‖ ^ 2)| ≤ D := hD _ ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) hxa 2⟩
        have e1 := squeezed_gradient_bound hd0 hd1 c0 c1 a0 a1 (b0 0) (b0 1) hw hDx hB₀
        have e2 : 0 ≤ (L / Real.pi) ^ 2 * (1 / (‖x‖ ^ 2 + r ^ 2)) := by positivity
        have e3 : 0 ≤ B₀ ^ 2 := sq_nonneg _
        simp only [C₂, Q]
        linarith
    · rw [indicator_of_notMem hx]
      have hx' : 3 * (L / (2 * B₀)) < ‖x‖ := by simpa [a, δ] using hx
      rw [filField_eq hB₀ hL hr hχ hx', sub_self, norm_zero]
      norm_num
  obtain ⟨hJi, hJ⟩ := integral_inv_sq_add ha hr
  have hball : (Metric.closedBall (0 : E2) a : Set E2) =ᵐ[volume] Metric.ball 0 a := by
    have hs : ∀ᵐ x : E2, x ∉ Metric.sphere (0 : E2) a := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 a)
    filter_upwards [hs] with x hx
    exact propext ⟨fun h => lt_of_le_of_ne (show dist x 0 ≤ a from h) hx, fun h => (show dist x 0 < a from h).le⟩
  have hi : IntegrableOn (fun x : E2 => (L / Real.pi) ^ 2 * (1 / (‖x‖ ^ 2 + r ^ 2)) + C₂) (Metric.closedBall 0 a) := by
    rw [integrableOn_congr_set_ae hball]
    exact (hJi.const_mul _).add (integrableOn_const measure_ball_lt_top.ne)
  have hI : ∫ x, ‖filField B₀ L r χ x - B₀ • ey‖ ^ 2 ≤ (L / Real.pi) ^ 2 * (Real.pi * (Real.log (a ^ 2 + r ^ 2) - Real.log (r ^ 2))) + C₂ * V := by
    calc ∫ x, ‖filField B₀ L r χ x - B₀ • ey‖ ^ 2
        ≤ ∫ x, (Metric.closedBall (0 : E2) a).indicator (fun x => (L / Real.pi) ^ 2 * (1 / (‖x‖ ^ 2 + r ^ 2)) + C₂) x :=
          integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hi.integrable_indicator Metric.isClosed_closedBall.measurableSet) (ae_of_all _ hpt)
      _ = ∫ x in Metric.ball (0 : E2) a, ((L / Real.pi) ^ 2 * (1 / (‖x‖ ^ 2 + r ^ 2)) + C₂) := by
          rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_congr_set hball]
      _ = _ := by
          rw [integral_add (hJi.const_mul _) (integrableOn_const measure_ball_lt_top.ne), integral_const_mul, hJ, setIntegral_const, smul_eq_mul, mul_comm C₂]
  have hlog1 : Real.log (a ^ 2 + r ^ 2) ≤ Real.log (a ^ 2 + 1) := Real.log_le_log (by positivity) (by nlinarith)
  have hlog2 : Real.log (r ^ 2) = -(2 * Real.log (1 / r)) := by
    rw [Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  rw [magEnergy]
  have h1 : ∫ x, ‖filField B₀ L r χ x - B₀ • ey‖ ^ 2 ≤ (L / Real.pi) ^ 2 * (Real.pi * (Real.log (a ^ 2 + 1) + 2 * Real.log (1 / r))) + C₂ * V := by
    refine hI.trans ?_
    have h2 : (L / Real.pi) ^ 2 * (Real.pi * (Real.log (a ^ 2 + r ^ 2) - Real.log (r ^ 2))) ≤ (L / Real.pi) ^ 2 * (Real.pi * (Real.log (a ^ 2 + 1) + 2 * Real.log (1 / r))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hpi.le) (sq_nonneg _)
      rw [hlog2]
      linarith
    linarith
  calc 1 / (8 * Real.pi) * ∫ x, ‖filField B₀ L r χ x - B₀ • ey‖ ^ 2
      ≤ 1 / (8 * Real.pi) * ((L / Real.pi) ^ 2 * (Real.pi * (Real.log (a ^ 2 + 1) + 2 * Real.log (1 / r))) + C₂ * V) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = L ^ 2 / (4 * Real.pi ^ 2) * Real.log (1 / r) + 1 / (8 * Real.pi) * ((L / Real.pi) ^ 2 * (Real.pi * Real.log (a ^ 2 + 1)) + C₂ * V) := by
        field_simp
        ring

end MagneticThreshold

end
