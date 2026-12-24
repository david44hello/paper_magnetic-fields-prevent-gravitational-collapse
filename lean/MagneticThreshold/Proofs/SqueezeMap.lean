/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The squeezing deformation -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-! ## Coordinates and derivatives -/

theorem e3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The coordinate `i` as a linear form. -/
abbrev dcoord (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

theorem hasFDerivAt_coord (i : Fin 3) (x : E3) : HasFDerivAt (fun y : E3 => y i) (dcoord i) x :=
  (dcoord i).hasFDerivAt

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ (fun y : E3 => y i) := (dcoord i).contDiff

/-- The slope `z / √(z² + ε²)` of the smoothed height. -/
def discSlope (ε : ℝ) (x : E3) : ℝ := x 2 / √(x 2 ^ 2 + ε ^ 2)

theorem discHeight_pos' {a ε : ℝ} (ha : 0 < a) (x : E3) : 0 < discHeight a ε x := by
  unfold discHeight; positivity

theorem discSq_pos {a ε : ℝ} (ha : 0 < a) (x : E3) : 0 < discSq a ε x := by
  have := discHeight_pos' (ε := ε) ha x
  unfold discSq; positivity

theorem discR_pos {a ε : ℝ} (ha : 0 < a) (x : E3) : 0 < √(discSq a ε x) := Real.sqrt_pos.2 (discSq_pos ha x)

theorem hasFDerivAt_discHeight' {a ε : ℝ} (hε : 0 < ε) (x : E3) :
    HasFDerivAt (discHeight a ε) (discSlope ε x • dcoord 2) x := by
  have h1 : HasFDerivAt (fun y : E3 => y 2 ^ 2 + ε ^ 2) ((2 * x 2) • dcoord 2) x := by
    refine (((hasFDerivAt_coord 2 x).pow 2).add_const (ε ^ 2)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  have h0 : 0 < x 2 ^ 2 + ε ^ 2 := by positivity
  refine ((h1.sqrt h0.ne').const_add a).congr_fderiv ?_
  have := Real.sqrt_pos.2 h0
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [discSlope, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

theorem hasFDerivAt_discSq {a ε : ℝ} (hε : 0 < ε) (x : E3) :
    HasFDerivAt (discSq a ε)
      ((2 * x 0) • dcoord 0 + (2 * x 1) • dcoord 1 + (2 * discHeight a ε x * discSlope ε x) • dcoord 2) x := by
  refine ((((hasFDerivAt_coord 0 x).pow 2).add ((hasFDerivAt_coord 1 x).pow 2)).add
    ((hasFDerivAt_discHeight' (a := a) hε x).pow 2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

theorem hasFDerivAt_discR {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (x : E3) :
    HasFDerivAt (fun y => √(discSq a ε y))
      ((x 0 / √(discSq a ε x)) • dcoord 0 + (x 1 / √(discSq a ε x)) • dcoord 1 +
        (discHeight a ε x * discSlope ε x / √(discSq a ε x)) • dcoord 2) x := by
  refine ((hasFDerivAt_discSq (a := a) hε x).sqrt (discSq_pos ha x).ne').congr_fderiv ?_
  have := discR_pos (ε := ε) ha x
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  field_simp

/-- The flux ratio of the explicit field. -/
def innerRatio (δ a ε : ℝ) (x : E3) : ℝ := δ ^ 2 / (√(discSq a ε x) * (√(discSq a ε x) + discHeight a ε x))

/-- The horizontal derivative of `innerRatio`, divided by the coordinate. -/
def innerA (δ a ε : ℝ) (x : E3) : ℝ :=
  -(δ ^ 2 * (2 * √(discSq a ε x) + discHeight a ε x) / (√(discSq a ε x) ^ 3 * (√(discSq a ε x) + discHeight a ε x) ^ 2))

theorem hasFDerivAt_innerRatio {δ a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (x : E3) :
    HasFDerivAt (innerRatio δ a ε)
      ((innerA δ a ε x * x 0) • dcoord 0 + (innerA δ a ε x * x 1) • dcoord 1 +
        (-(δ ^ 2 * discSlope ε x / √(discSq a ε x) ^ 3)) • dcoord 2) x := by
  have hr := discR_pos (ε := ε) ha x
  have hh := discHeight_pos' (ε := ε) ha x
  have h1 := hasFDerivAt_discR (a := a) ha hε x
  have h2 := h1.add (hasFDerivAt_discHeight' (a := a) hε x)
  have h3 := h1.mul h2
  have h4 := ((hasDerivAt_inv (mul_pos hr (add_pos hr hh)).ne').comp_hasFDerivAt x h3).const_mul (δ ^ 2)
  have h5 : innerRatio δ a ε = fun y => δ ^ 2 * ((fun u : ℝ => u⁻¹) ∘ ((fun y => √(discSq a ε y)) *
      ((fun y => √(discSq a ε y)) + discHeight a ε))) y := by
    funext y; simp [innerRatio, div_eq_mul_inv]
  rw [h5]
  refine h4.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [innerA, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, Pi.add_apply]
  generalize √(discSq a ε x) = r at *
  generalize discHeight a ε x = h at *
  field_simp
  ring

theorem hasFDerivAt_normSq (x : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) ((2 * x 0) • dcoord 0 + (2 * x 1) • dcoord 1 + (2 * x 2) • dcoord 2) x := by
  have h5 : (fun y : E3 => ‖y‖ ^ 2) = fun y => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := funext e3_norm_sq
  rw [h5]
  refine ((((hasFDerivAt_coord 0 x).pow 2).add ((hasFDerivAt_coord 1 x).pow 2)).add
    ((hasFDerivAt_coord 2 x).pow 2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp

/-- The horizontal derivative of `squeezeRatio`, divided by the coordinate. -/
def squeezeA (δ a ε : ℝ) (χ : ℝ → ℝ) (x : E3) : ℝ :=
  (1 - χ (‖x‖ ^ 2)) * innerA δ a ε x + 2 * deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x)

/-- The vertical derivative of `squeezeRatio`. -/
def squeezeC (δ a ε : ℝ) (χ : ℝ → ℝ) (x : E3) : ℝ :=
  (1 - χ (‖x‖ ^ 2)) * (-(δ ^ 2 * discSlope ε x / √(discSq a ε x) ^ 3)) + 2 * x 2 * deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x)

theorem squeezeRatio_eq (δ a ε : ℝ) (χ : ℝ → ℝ) (x : E3) :
    squeezeRatio δ a ε χ x = (1 - χ (‖x‖ ^ 2)) * innerRatio δ a ε x + χ (‖x‖ ^ 2) := rfl

theorem hasFDerivAt_squeezeRatio {δ a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x : E3) :
    HasFDerivAt (squeezeRatio δ a ε χ)
      ((squeezeA δ a ε χ x * x 0) • dcoord 0 + (squeezeA δ a ε χ x * x 1) • dcoord 1 + squeezeC δ a ε χ x • dcoord 2) x := by
  have hd : HasDerivAt χ (deriv χ (‖x‖ ^ 2)) (‖x‖ ^ 2) := (hχ.smooth.differentiable (by simp) _).hasDerivAt
  have h1 := hd.comp_hasFDerivAt x (hasFDerivAt_normSq x)
  have h2 := (h1.const_sub 1).mul (hasFDerivAt_innerRatio (δ := δ) ha hε x)
  refine (h2.add h1).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [squeezeA, squeezeC, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, smul_eq_mul,
    Function.comp]
  ring

theorem dcoord_single (i j : Fin 3) : dcoord i (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  simp [dcoord]

theorem fderiv_squeezeRatio {δ a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x : E3) :
    fderiv ℝ (squeezeRatio δ a ε χ) x (EuclideanSpace.single 0 1) = squeezeA δ a ε χ x * x 0 ∧
    fderiv ℝ (squeezeRatio δ a ε χ) x (EuclideanSpace.single 1 1) = squeezeA δ a ε χ x * x 1 ∧
    fderiv ℝ (squeezeRatio δ a ε χ) x (EuclideanSpace.single 2 1) = squeezeC δ a ε χ x := by
  rw [(hasFDerivAt_squeezeRatio ha hε hχ x).fderiv]
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, dcoord_single, smul_eq_mul] <;> simp

/-- The components of the squeezed field. -/
theorem squeezeField_apply {B₀ δ a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x : E3) :
    squeezeField B₀ δ a ε χ x 0 = B₀ * (-(x 0 / 2) * squeezeC δ a ε χ x) ∧
    squeezeField B₀ δ a ε χ x 1 = B₀ * (-(x 1 / 2) * squeezeC δ a ε χ x) ∧
    squeezeField B₀ δ a ε χ x 2 = B₀ * (squeezeRatio δ a ε χ x + squeezeA δ a ε χ x * (x 0 ^ 2 + x 1 ^ 2) / 2) := by
  obtain ⟨h0, h1, h2⟩ := fderiv_squeezeRatio ha hε hχ x
  refine ⟨?_, ?_, ?_⟩
  · simp [squeezeField, h2]
  · simp [squeezeField, h2]
  · simp [squeezeField, h0, h1]; left; ring

theorem discR_sq {a ε : ℝ} (ha : 0 < a) (x : E3) :
    √(discSq a ε x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + discHeight a ε x ^ 2 := by
  rw [Real.sq_sqrt (discSq_pos ha x).le, discSq]

/-- `q + ½ (x ∂ₓ q + y ∂_y q) = δ² t / (2 d^(3/2))`. -/
theorem innerRatio_vertical {δ a ε : ℝ} (ha : 0 < a) (x : E3) :
    innerRatio δ a ε x + innerA δ a ε x * (x 0 ^ 2 + x 1 ^ 2) / 2 = δ ^ 2 * discHeight a ε x / (2 * √(discSq a ε x) ^ 3) := by
  have hr := discR_pos (ε := ε) ha x
  have hh := discHeight_pos' (ε := ε) ha x
  have h2 : x 0 ^ 2 + x 1 ^ 2 = √(discSq a ε x) ^ 2 - discHeight a ε x ^ 2 := by rw [discR_sq ha x]; ring
  rw [h2]
  simp only [innerA, innerRatio]
  generalize √(discSq a ε x) = r at *
  generalize discHeight a ε x = h at *
  field_simp
  ring

theorem abs_le_discHeight {a ε : ℝ} (ha : 0 < a) (x : E3) : |x 2| ≤ discHeight a ε x := by
  have h1 : √(x 2 ^ 2) ≤ √(x 2 ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  rw [Real.sqrt_sq_eq_abs] at h1
  unfold discHeight; linarith

theorem normSq_le_discSq {a ε : ℝ} (ha : 0 < a) (x : E3) : ‖x‖ ^ 2 ≤ discSq a ε x := by
  have h1 : x 2 ^ 2 ≤ discHeight a ε x ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_discHeight ha x) 2
  rw [e3_norm_sq, discSq]; linarith

theorem innerRatio_pos {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (x : E3) : 0 < innerRatio δ a ε x := by
  have hr := discR_pos (ε := ε) ha x
  have hh := discHeight_pos' (ε := ε) ha x
  unfold innerRatio; positivity

theorem innerRatio_le {δ a ε : ℝ} (ha : 0 < a) (x : E3) (hx : 0 < ‖x‖) :
    innerRatio δ a ε x ≤ δ ^ 2 / ‖x‖ ^ 2 := by
  have hr := discR_pos (ε := ε) ha x
  have hh := discHeight_pos' (ε := ε) ha x
  have h1 := normSq_le_discSq (ε := ε) ha x
  have h2 : √(discSq a ε x) ^ 2 = discSq a ε x := Real.sq_sqrt (discSq_pos ha x).le
  unfold innerRatio
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith

theorem discSlope_sq_le {ε : ℝ} (hε : 0 < ε) (x : E3) : discSlope ε x ^ 2 ≤ 1 := by
  have h0 : 0 < x 2 ^ 2 + ε ^ 2 := by positivity
  rw [discSlope, div_pow, Real.sq_sqrt h0.le, div_le_one h0]
  nlinarith [sq_nonneg ε]

theorem abs_coord_le (i : Fin 3) (x : E3) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i

theorem norm_le_sum_abs (x : E3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [e3_norm_sq, ← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)), mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

theorem discHeight_le_discR {a ε : ℝ} (ha : 0 < a) (x : E3) : discHeight a ε x ≤ √(discSq a ε x) := by
  apply Real.le_sqrt_of_sq_le
  unfold discSq; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem switch_deriv_zero {δ : ℝ} {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) {s : ℝ} (hs : s < (2 * δ) ^ 2) : deriv χ s = 0 := by
  have : χ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with u hu using hχ.zero u (le_of_lt hu)
  rw [this.deriv_eq]; simp

theorem switch_mem {δ : ℝ} (hδ : 0 < δ) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (s : ℝ) : 0 ≤ χ s ∧ χ s ≤ 1 := by
  constructor
  · rw [← hχ.zero (min s ((2 * δ) ^ 2)) (min_le_right _ _)]
    exact hχ.mono (min_le_left _ _)
  · rw [← hχ.one (max s ((3 * δ) ^ 2)) (le_max_right _ _)]
    exact hχ.mono (le_max_left _ _)

theorem contDiff_discRoot {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (fun x : E3 => √(x 2 ^ 2 + ε ^ 2)) :=
  (((contDiff_coord 2).pow 2).add contDiff_const).sqrt fun x => by positivity

theorem contDiff_discHeight' {a ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (discHeight a ε) :=
  contDiff_const.add (contDiff_discRoot hε)

theorem contDiff_discSq {a ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (discSq a ε) :=
  (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add ((contDiff_discHeight' hε).pow 2)

theorem contDiff_discR {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ContDiff ℝ ∞ (fun x => √(discSq a ε x)) :=
  (contDiff_discSq hε).sqrt fun x => (discSq_pos ha x).ne'

theorem contDiff_innerRatio {δ a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ContDiff ℝ ∞ (innerRatio δ a ε) :=
  contDiff_const.div ((contDiff_discR ha hε).mul ((contDiff_discR ha hε).add (contDiff_discHeight' hε))) fun x =>
    (mul_pos (discR_pos ha x) (add_pos (discR_pos ha x) (discHeight_pos' ha x))).ne'

theorem exists_switch {δ : ℝ} (hδ : 0 < δ) : ∃ χ, IsSwitch δ χ := by
  have hp : 0 < (3 * δ) ^ 2 - (2 * δ) ^ 2 := by nlinarith
  refine ⟨fun s => Real.smoothTransition ((s - (2 * δ) ^ 2) / ((3 * δ) ^ 2 - (2 * δ) ^ 2)), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · intro s t hst
    apply Real.smoothTransition.monotone
    gcongr
  · intro s hs
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
  · intro s hs
    exact Real.smoothTransition.one_of_one_le ((one_le_div hp).2 (by linarith))

theorem squeezeRatio_facts {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) :
    ContDiff ℝ ∞ (squeezeRatio δ a ε χ) ∧ (∀ x, 0 < squeezeRatio δ a ε χ x) ∧ (∀ x, 3 * δ ≤ ‖x‖ → squeezeRatio δ a ε χ x = 1) := by
  refine ⟨?_, fun x => ?_, fun x hx => ?_⟩
  · have h1 : ContDiff ℝ ∞ (fun x : E3 => χ (‖x‖ ^ 2)) := hχ.smooth.comp (contDiff_norm_sq ℝ)
    exact ((contDiff_const.sub h1).mul (contDiff_innerRatio ha hε)).add h1
  · have h1 := innerRatio_pos (ε := ε) hδ ha x
    obtain ⟨h2, h3⟩ := switch_mem hδ hχ (‖x‖ ^ 2)
    rw [squeezeRatio_eq]
    rcases h3.lt_or_eq with h | h
    · have := mul_pos (sub_pos.2 h) h1
      linarith
    · rw [h]; norm_num
  · have : χ (‖x‖ ^ 2) = 1 := hχ.one _ (pow_le_pow_left₀ (by positivity) hx 2)
    rw [squeezeRatio_eq, this]; ring

/-- The vertical component of the squeezed field is positive. -/
theorem squeezeField_vertical_pos {B₀ δ a ε : ℝ} (hB₀ : 0 < B₀) (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x : E3) :
    0 < squeezeField B₀ δ a ε χ x 2 := by
  rw [(squeezeField_apply ha hε hχ x).2.2]
  apply mul_pos hB₀
  have hr := discR_pos (ε := ε) ha x
  have hh := discHeight_pos' (ε := ε) ha x
  obtain ⟨h2, h3⟩ := switch_mem hδ hχ (‖x‖ ^ 2)
  have h4 := innerRatio_vertical (δ := δ) (ε := ε) ha x
  have h5 : squeezeRatio δ a ε χ x + squeezeA δ a ε χ x * (x 0 ^ 2 + x 1 ^ 2) / 2 =
      (1 - χ (‖x‖ ^ 2)) * (δ ^ 2 * discHeight a ε x / (2 * √(discSq a ε x) ^ 3)) + χ (‖x‖ ^ 2) +
        (x 0 ^ 2 + x 1 ^ 2) * (deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x)) := by
    rw [squeezeRatio_eq, squeezeA, ← h4]; ring
  have h6 : 0 ≤ deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x) := by
    rcases lt_or_ge (‖x‖ ^ 2) ((2 * δ) ^ 2) with h | h
    · rw [switch_deriv_zero hχ h]; simp
    · apply mul_nonneg hχ.mono.deriv_nonneg
      have h7 : 0 < ‖x‖ ^ 2 := lt_of_lt_of_le (by positivity) h
      have h8 := innerRatio_le (δ := δ) (ε := ε) ha x (by
        by_contra h0; have : ‖x‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _); rw [this] at h7; norm_num at h7)
      have h9 : δ ^ 2 / ‖x‖ ^ 2 ≤ 1 := by rw [div_le_one h7]; nlinarith
      linarith
  have h7 : 0 < δ ^ 2 * discHeight a ε x / (2 * √(discSq a ε x) ^ 3) := by positivity
  rw [h5]
  have h8 := mul_nonneg (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) h6
  rcases h3.lt_or_eq with h | h
  · have := mul_pos (sub_pos.2 h) h7
    linarith
  · rw [h]; linarith

/-- Near the origin the squeezed field is a multiple of the explicit field, and the label is explicit. -/
theorem squeezeField_inner {B₀ δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) {x : E3}
    (hx : ‖x‖ < 2 * δ) :
    squeezeField B₀ δ a ε χ x = (δ ^ 2 * B₀ / 2) • discField a ε x ∧
      squeezeMap δ a ε χ x 0 ^ 2 + squeezeMap δ a ε χ x 1 ^ 2 = δ ^ 2 * (1 - discHeight a ε x * discPot a ε x) := by
  have hr := discR_pos (ε := ε) ha x
  have hh := discHeight_pos' (ε := ε) ha x
  have h1 : ‖x‖ ^ 2 < (2 * δ) ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num)
  have h2 := hχ.zero _ h1.le
  have h3 := switch_deriv_zero hχ h1
  have h4 := innerRatio_vertical (δ := δ) (ε := ε) ha x
  have hQ : squeezeRatio δ a ε χ x = innerRatio δ a ε x := by rw [squeezeRatio_eq, h2]; ring
  have hA : squeezeA δ a ε χ x = innerA δ a ε x := by rw [squeezeA, h2, h3]; ring
  have hC : squeezeC δ a ε χ x = -(δ ^ 2 * discSlope ε x / √(discSq a ε x) ^ 3) := by rw [squeezeC, h2, h3]; ring
  obtain ⟨e0, e1, e2⟩ := squeezeField_apply (B₀ := B₀) ha hε hχ x
  constructor
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, e0, hC]
      simp [discField, discSlope]; ring
    · simp only [Fin.mk_one, Fin.isValue, e1, hC]
      simp [discField, discSlope]; ring
    · simp only [Fin.reduceFinMk, Fin.isValue, e2, hQ, hA, h4]
      simp [discField]; field_simp
  · have h5 : squeezeMap δ a ε χ x 0 ^ 2 + squeezeMap δ a ε χ x 1 ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * innerRatio δ a ε x := by
      have := Real.sq_sqrt ((squeezeRatio_facts hδ ha hε hχ).2.1 x).le
      rw [← hQ, ← this]
      simp [squeezeMap]; ring
    have h6 : x 0 ^ 2 + x 1 ^ 2 = √(discSq a ε x) ^ 2 - discHeight a ε x ^ 2 := by rw [discR_sq ha x]; ring
    rw [h5, h6, innerRatio, discPot]
    generalize √(discSq a ε x) = r at *
    generalize discHeight a ε x = h at *
    field_simp
    ring

theorem squeeze_vert_pos {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x : E3) :
    0 < squeezeRatio δ a ε χ x + squeezeA δ a ε χ x * (x 0 ^ 2 + x 1 ^ 2) / 2 := by
  have h := squeezeField_vertical_pos one_pos hδ ha hε hχ x
  rwa [(squeezeField_apply ha hε hχ x).2.2, one_mul] at h

/-- The determinant in coordinates. -/
theorem det_e3 (L : E3 →L[ℝ] E3) : L.det =
    L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 * L (EuclideanSpace.single 2 1) 2 -
    L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 2 1) 1 * L (EuclideanSpace.single 1 1) 2 -
    L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 2 1) 2 +
    L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 2 1) 1 * L (EuclideanSpace.single 0 1) 2 +
    L (EuclideanSpace.single 2 1) 0 * L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 2 -
    L (EuclideanSpace.single 2 1) 0 * L (EuclideanSpace.single 1 1) 1 * L (EuclideanSpace.single 0 1) 2 := by
  have h : L.det = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (L : E3 →ₗ[ℝ] E3)).det := (LinearMap.det_toMatrix _ _).symm
  rw [h, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- A smooth bijection with an invertible derivative has a smooth inverse. -/
theorem exists_smooth_inverse_e3 {Y : E3 → E3} (hY : ContDiff ℝ ∞ Y) (hb : Function.Bijective Y) (hd : ∀ x, (fderiv ℝ Y x).det ≠ 0) :
    ∃ X : E3 → E3, ContDiff ℝ ∞ X ∧ Function.LeftInverse Y X ∧ Function.RightInverse Y X := by
  have hl : ∀ y, Y ((Equiv.ofBijective Y hb).symm y) = y := (Equiv.ofBijective Y hb).apply_symm_apply
  have hr : ∀ x, (Equiv.ofBijective Y hb).symm (Y x) = x := (Equiv.ofBijective Y hb).symm_apply_apply
  refine ⟨(Equiv.ofBijective Y hb).symm, ?_, hl, hr⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨x, rfl⟩ := hb.2 y
  have hc : ContDiffAt ℝ ∞ Y x := hY.contDiffAt
  have hf : HasFDerivAt Y (((fderiv ℝ Y x).toContinuousLinearEquivOfDetNeZero (hd x) : E3 ≃L[ℝ] E3) : E3 →L[ℝ] E3) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hY.differentiable (by simp) x).hasFDerivAt
  have h1 := hc.to_localInverse hf (by simp)
  refine h1.congr_of_eventuallyEq ?_
  have h2 := (hc.hasStrictFDerivAt' hf (by simp)).eventually_right_inverse
  filter_upwards [h2] with z hz
  have h3 := congrArg (Equiv.ofBijective Y hb).symm hz
  rw [hr] at h3
  exact h3.symm

/-- The derivative of the squeezing map. -/
theorem fderiv_squeezeMap {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x v : E3) :
    ContDiff ℝ ∞ (squeezeMap δ a ε χ) ∧
    fderiv ℝ (squeezeMap δ a ε χ) x v 0 = √(squeezeRatio δ a ε χ x) * v 0 + x 0 / (2 * √(squeezeRatio δ a ε χ x)) *
      (squeezeA δ a ε χ x * x 0 * v 0 + squeezeA δ a ε χ x * x 1 * v 1 + squeezeC δ a ε χ x * v 2) ∧
    fderiv ℝ (squeezeMap δ a ε χ) x v 1 = √(squeezeRatio δ a ε χ x) * v 1 + x 1 / (2 * √(squeezeRatio δ a ε χ x)) *
      (squeezeA δ a ε χ x * x 0 * v 0 + squeezeA δ a ε χ x * x 1 * v 1 + squeezeC δ a ε χ x * v 2) ∧
    fderiv ℝ (squeezeMap δ a ε χ) x v 2 = v 2 := by
  obtain ⟨hQ, hQp, -⟩ := squeezeRatio_facts hδ ha hε hχ
  have hs : ContDiff ℝ ∞ (fun x => √(squeezeRatio δ a ε χ x)) := hQ.sqrt fun x => (hQp x).ne'
  have hY : ContDiff ℝ ∞ (squeezeMap δ a ε χ) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [squeezeMap] using (contDiff_coord 0).mul hs
    · simpa [squeezeMap] using (contDiff_coord 1).mul hs
    · simpa [squeezeMap] using contDiff_coord 2
  have hsd := (hasFDerivAt_squeezeRatio ha hε hχ x).sqrt (hQp x).ne'
  have hF : HasFDerivAt (squeezeMap δ a ε χ) (fderiv ℝ (squeezeMap δ a ε χ) x) x := (hY.differentiable (by simp) x).hasFDerivAt
  have hsp := Real.sqrt_pos.2 (hQp x)
  refine ⟨hY, ?_, ?_, ?_⟩
  · have h1 := ((dcoord 0).hasFDerivAt.comp x hF).unique (((hasFDerivAt_coord 0 x).mul hsd).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [squeezeMap]))
    have h2 := DFunLike.congr_fun h1 v
    simp at h2
    rw [h2]; field_simp; ring
  · have h1 := ((dcoord 1).hasFDerivAt.comp x hF).unique (((hasFDerivAt_coord 1 x).mul hsd).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [squeezeMap]))
    have h2 := DFunLike.congr_fun h1 v
    simp at h2
    rw [h2]; field_simp; ring
  · have h1 := ((dcoord 2).hasFDerivAt.comp x hF).unique ((hasFDerivAt_coord 2 x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [squeezeMap]))
    have h2 := DFunLike.congr_fun h1 v
    simpa using h2

theorem det_squeezeMap {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x : E3) :
    (fderiv ℝ (squeezeMap δ a ε χ) x).det = squeezeRatio δ a ε χ x + squeezeA δ a ε χ x * (x 0 ^ 2 + x 1 ^ 2) / 2 := by
  have hsp := Real.sqrt_pos.2 ((squeezeRatio_facts hδ ha hε hχ).2.1 x)
  have hsq := Real.sq_sqrt ((squeezeRatio_facts hδ ha hε hχ).2.1 x).le
  have h := fun v => (fderiv_squeezeMap hδ ha hε hχ x v).2
  rw [det_e3]
  simp only [(h _).1, (h _).2.1, (h _).2.2]
  simp
  generalize √(squeezeRatio δ a ε χ x) = p at hsp hsq ⊢
  rw [← hsq]
  field_simp
  ring

/-- The points with the same direction and height. -/
def horRay (x : E3) (s : ℝ) : E3 := !₂[0, 0, x 2] + s • !₂[x 0, x 1, 0]

theorem horRay_apply (x : E3) (s : ℝ) : horRay x s 0 = s * x 0 ∧ horRay x s 1 = s * x 1 ∧ horRay x s 2 = x 2 := by
  simp [horRay]

/-- On each horizontal ray the label grows. -/
theorem strictMono_horRay {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) (x : E3) :
    StrictMono (fun s : ℝ => s * √(squeezeRatio δ a ε χ (horRay x s))) ∧
      Continuous (fun s : ℝ => s * √(squeezeRatio δ a ε χ (horRay x s))) := by
  have hQp := (squeezeRatio_facts hδ ha hε hχ).2.1
  have hd : ∀ s : ℝ, ∃ c, 0 < c ∧ HasDerivAt (fun s : ℝ => s * √(squeezeRatio δ a ε χ (horRay x s))) c s := by
    intro s
    have h1 : HasDerivAt (horRay x) !₂[x 0, x 1, 0] s := by
      have := ((hasDerivAt_id s).smul_const (!₂[x 0, x 1, 0] : E3)).const_add (!₂[0, 0, x 2] : E3)
      exact this.congr_deriv (one_smul _ _)
    have h2 := (hasFDerivAt_squeezeRatio ha hε hχ (horRay x s)).comp_hasDerivAt s h1
    have h3 := (hasDerivAt_id s).mul (h2.sqrt (hQp _).ne')
    obtain ⟨r0, r1, r2⟩ := horRay_apply x s
    have hsp := Real.sqrt_pos.2 (hQp (horRay x s))
    have hsq := Real.sq_sqrt (hQp (horRay x s)).le
    refine ⟨_, ?_, h3⟩
    have h4 := squeeze_vert_pos hδ ha hε hχ (horRay x s)
    have h5 := div_pos h4 hsp
    convert h5 using 1
    simp [r0, r1]
    rw [eq_div_iff hsp.ne']
    field_simp
    rw [hsq]; ring
  choose c hc hd using hd
  constructor
  · apply strictMono_of_deriv_pos
    intro s; rw [(hd s).deriv]; exact hc s
  · exact continuous_iff_continuousAt.2 fun s => (hd s).continuousAt

theorem squeezeMap_apply (δ a ε : ℝ) (χ : ℝ → ℝ) (x : E3) :
    squeezeMap δ a ε χ x 0 = x 0 * √(squeezeRatio δ a ε χ x) ∧ squeezeMap δ a ε χ x 1 = x 1 * √(squeezeRatio δ a ε χ x) ∧
      squeezeMap δ a ε χ x 2 = x 2 := by
  simp [squeezeMap]

theorem e3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

/-- The points of space as pairs of a point of the plane and a height. -/
def planeEquiv : E2 × ℝ ≃ᵐ E3 :=
  ((((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem planeEquiv_apply (p : E2 × ℝ) : planeEquiv p = overPoint p.1 p.2 := by
  refine e3_ext ?_ ?_ ?_ <;> rfl

theorem planeEquiv_symm_apply (x : E3) : planeEquiv.symm x = (!₂[x 0, x 1], x 2) := by
  rw [MeasurableEquiv.symm_apply_eq, planeEquiv_apply]
  exact e3_ext (by simp [overPoint]) (by simp [overPoint]) (by simp [overPoint])

theorem measurePreserving_planeEquiv : MeasurePreserving planeEquiv (volume : Measure (E2 × ℝ)) volume :=
  ((((PiLp.volume_preserving_ofLp (Fin 2)).prod (MeasurePreserving.id volume)).trans Measure.measurePreserving_swap).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm).trans (PiLp.volume_preserving_toLp (Fin 3))

theorem squeezeMap_bijective {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) :
    Function.Bijective (squeezeMap δ a ε χ) := by
  obtain ⟨-, hQp, hQ1⟩ := squeezeRatio_facts hδ ha hε hχ
  constructor
  · intro x y hxy
    obtain ⟨x0, x1, x2⟩ := squeezeMap_apply δ a ε χ x
    obtain ⟨y0, y1, y2⟩ := squeezeMap_apply δ a ε χ y
    rw [← hxy] at y0 y1 y2
    rw [x0] at y0; rw [x1] at y1; rw [x2] at y2
    have hx := Real.sqrt_pos.2 (hQp x)
    have hy := Real.sqrt_pos.2 (hQp y)
    set p := √(squeezeRatio δ a ε χ x) with hp
    set q := √(squeezeRatio δ a ε χ y) with hq
    have hy0 : y 0 = p / q * x 0 := by field_simp; linarith
    have hy1 : y 1 = p / q * x 1 := by field_simp; linarith
    obtain ⟨r0, r1, r2⟩ := horRay_apply x (p / q)
    have e1 : horRay x (p / q) = y := e3_ext (by rw [r0, hy0]) (by rw [r1, hy1]) (by rw [r2, y2])
    obtain ⟨s0, s1, s2⟩ := horRay_apply x 1
    have e2 : horRay x 1 = x := e3_ext (by rw [s0, one_mul]) (by rw [s1, one_mul]) s2
    have h1 : p / q = 1 := by
      apply (strictMono_horRay hδ ha hε hχ x).1.injective
      simp only [e1, e2, ← hp, ← hq]
      field_simp
    rw [← e1, h1, e2]
  · intro u
    by_cases hu : u 0 = 0 ∧ u 1 = 0
    · refine ⟨u, ?_⟩
      obtain ⟨x0, x1, x2⟩ := squeezeMap_apply δ a ε χ u
      exact e3_ext (by rw [x0, hu.1, zero_mul]) (by rw [x1, hu.2, zero_mul]) x2
    · have hw : 0 < u 0 ^ 2 + u 1 ^ 2 := by
        by_contra h
        apply hu
        constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      obtain ⟨S, hS1, hS⟩ : ∃ S : ℝ, 1 ≤ S ∧ (3 * δ) ^ 2 ≤ S * (u 0 ^ 2 + u 1 ^ 2) := by
        refine ⟨max 1 ((3 * δ) ^ 2 / (u 0 ^ 2 + u 1 ^ 2)), le_max_left _ _, ?_⟩
        rw [← div_le_iff₀ hw]; exact le_max_right _ _
      have h1 : squeezeRatio δ a ε χ (horRay u S) = 1 := by
        apply hQ1
        apply le_of_sq_le_sq _ (norm_nonneg _)
        obtain ⟨r0, r1, r2⟩ := horRay_apply u S
        rw [e3_norm_sq, r0, r1, r2]
        have h2 : S * (u 0 ^ 2 + u 1 ^ 2) ≤ S * S * (u 0 ^ 2 + u 1 ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hw.le; nlinarith
        nlinarith [sq_nonneg (u 2)]
      have h2 := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ S) (strictMono_horRay hδ ha hε hχ u).2.continuousOn
      obtain ⟨s, -, hs⟩ := h2 (show (1 : ℝ) ∈ _ by simp [h1, hS1])
      refine ⟨horRay u s, ?_⟩
      obtain ⟨r0, r1, r2⟩ := horRay_apply u s
      obtain ⟨x0, x1, x2⟩ := squeezeMap_apply δ a ε χ (horRay u s)
      simp only at hs
      refine e3_ext ?_ ?_ (by rw [x2, r2])
      · rw [x0, r0, mul_right_comm, hs, one_mul]
      · rw [x1, r1, mul_right_comm, hs, one_mul]

/-- The squeezing map is the inverse of a smooth deformation that is the identity outside a ball, and the squeezed field is the image of the uniform field. -/
theorem squeezeMap_deformation {B₀ δ a ε : ℝ} (hB₀ : 0 < B₀) (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) :
    ∃ X : E3 → E3, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ (squeezeMap δ a ε χ) ∧ Function.LeftInverse (squeezeMap δ a ε χ) X ∧
      Function.RightInverse (squeezeMap δ a ε χ) X ∧ (∀ y, 3 * δ ≤ ‖y‖ → X y = y) ∧
      (∀ y, squeezeField B₀ δ a ε χ (X y) = ((fderiv ℝ X y).det)⁻¹ • fderiv ℝ X y (B₀ • ez)) ∧
      ∀ x, (fderiv ℝ (squeezeMap δ a ε χ) x).det = squeezeField B₀ δ a ε χ x 2 / B₀ := by
  obtain ⟨hQ, hQp, hQ1⟩ := squeezeRatio_facts hδ ha hε hχ
  have hY := (fderiv_squeezeMap hδ ha hε hχ 0 0).1
  have hdet : ∀ x, (fderiv ℝ (squeezeMap δ a ε χ) x).det ≠ 0 := fun x => by
    rw [det_squeezeMap hδ ha hε hχ x]; exact (squeeze_vert_pos hδ ha hε hχ x).ne'
  obtain ⟨X, hX, hl, hr⟩ := exists_smooth_inverse_e3 hY (squeezeMap_bijective hδ ha hε hχ) hdet
  refine ⟨X, hX, hY, hl, hr, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x0, x1, x2⟩ := squeezeMap_apply δ a ε χ y
    rw [hQ1 y hy, Real.sqrt_one, mul_one] at x0 x1
    have h1 : squeezeMap δ a ε χ y = y := e3_ext x0 x1 x2
    have h2 := hr y
    rwa [h1] at h2
  · intro y
    set x := X y with hx
    have hyx : squeezeMap δ a ε χ x = y := hl y
    have h1 : (fderiv ℝ X y).comp (fderiv ℝ (squeezeMap δ a ε χ) x) = ContinuousLinearMap.id ℝ E3 := by
      have h2 : HasFDerivAt X (fderiv ℝ X y) (squeezeMap δ a ε χ x) := by
        rw [hyx]; exact (hX.differentiable (by simp) y).hasFDerivAt
      have h3 := h2.comp x (hY.differentiable (by simp) x).hasFDerivAt
      have h4 : X ∘ squeezeMap δ a ε χ = id := funext hr
      rw [h4] at h3
      exact h3.unique (hasFDerivAt_id x)
    have h2 : (fderiv ℝ X y).det * (fderiv ℝ (squeezeMap δ a ε χ) x).det = 1 := by
      have h3 := congrArg ContinuousLinearMap.det h1
      simpa [ContinuousLinearMap.det] using h3
    have h3 : fderiv ℝ (squeezeMap δ a ε χ) x (squeezeField B₀ δ a ε χ x) = (fderiv ℝ (squeezeMap δ a ε χ) x).det • (B₀ • ez) := by
      obtain ⟨-, g0, g1, g2⟩ := fderiv_squeezeMap hδ ha hε hχ x (squeezeField B₀ δ a ε χ x)
      obtain ⟨b0, b1, b2⟩ := squeezeField_apply (B₀ := B₀) ha hε hχ x
      have hsp := Real.sqrt_pos.2 (hQp x)
      have hsq := Real.sq_sqrt (hQp x).le
      rw [det_squeezeMap hδ ha hε hχ x]
      rw [b0, b1, b2] at g0 g1
      rw [b2] at g2
      refine e3_ext ?_ ?_ ?_
      · rw [g0]; simp [ez]; field_simp; rw [hsq]; ring
      · rw [g1]; simp [ez]; field_simp; rw [hsq]; ring
      · rw [g2]; simp [ez]; ring
    have h4 := congrArg (fderiv ℝ X y) h3
    have h5 := DFunLike.congr_fun h1 (squeezeField B₀ δ a ε χ x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h5
    rw [h5, map_smul] at h4
    rw [h4, eq_inv_of_mul_eq_one_right h2]
  · intro x
    rw [det_squeezeMap hδ ha hε hχ x, (squeezeField_apply ha hε hχ x).2.2]
    field_simp


end MagneticThreshold

end
