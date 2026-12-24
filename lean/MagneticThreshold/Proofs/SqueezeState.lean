/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.LineLoad
public import MagneticThreshold.Proofs.SqueezeMap
public import MagneticThreshold.Proofs.DiscField
public import MagneticThreshold.Proofs.Energy

/-! # States of the class with a squeezed bundle -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem memLp_six_fifths_of_bounded {f : E3 → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) {K : ℝ} (hK : ∀ x, f x ≤ K) :
    MemLp f (6 / 5) volume := by
  have ht : ((6 / 5 : ℝ≥0∞)).toReal = 6 / 5 := by simp
  have hne : (6 / 5 : ℝ≥0∞) ≠ 0 := by simp
  have hnt : (6 / 5 : ℝ≥0∞) ≠ ⊤ := by simp [ENNReal.div_eq_top]
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable hne hnt, ht]
  refine (hf.const_mul (K ^ (1 / 5 : ℝ))).mono' (hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (h0 x)]
  have h1 : f x ^ (6 / 5 : ℝ) = f x ^ (1 / 5 : ℝ) * f x := by
    rw [show (6 / 5 : ℝ) = 1 / 5 + 1 by norm_num, Real.rpow_add_one' (h0 x) (by norm_num)]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (h0 x) (hK x) (by norm_num)) (h0 x)

theorem discHeight_layer {a ε : ℝ} (hε : 0 < ε) {y : E3} (hy : |y 2| < ε) : discHeight a ε y ≤ a + 2 * ε := by
  unfold discHeight
  have h1 : √(y 2 ^ 2 + ε ^ 2) ≤ 2 * ε := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : y 2 ^ 2 < ε ^ 2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hy (abs_nonneg _) two_ne_zero
    nlinarith
  linarith

/-- Points of the layer whose label is small lie in the cylinder of radius `δ`. -/
theorem horizontal_lt {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (haδ : a < δ / 4) (hε : 0 < ε) (hεa : ε ≤ a)
    {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) {x : E3} (hx2 : |x 2| < ε)
    (hlab : squeezeMap δ a ε χ x 0 ^ 2 + squeezeMap δ a ε χ x 1 ^ 2 < δ ^ 2 * (1 - (a + 2 * ε) / δ)) :
    x 0 ^ 2 + x 1 ^ 2 < δ ^ 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hwp : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_lt_of_le hδ2 hcon
  set w := √(x 0 ^ 2 + x 1 ^ 2) with hwdef
  have hw0 : 0 < w := Real.sqrt_pos.2 hwp
  have hwsq : w ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hwp.le
  have hdw : δ ≤ w := by apply le_of_sq_le_sq _ hw0.le; rw [hwsq]; exact hcon
  have hs1 : δ / w ≤ 1 := (div_le_one hw0).2 hdw
  have hs0 : 0 < δ / w := by positivity
  obtain ⟨hmono, -⟩ := strictMono_horRay hδ ha hε hχ x
  have h1 := hmono.monotone hs1
  obtain ⟨r0, r1, r2⟩ := horRay_apply x (δ / w)
  obtain ⟨s0, s1, s2⟩ := horRay_apply x 1
  have e2 : horRay x 1 = x := e3_ext (by rw [s0, one_mul]) (by rw [s1, one_mul]) s2
  simp only [e2, one_mul] at h1
  generalize horRay x (δ / w) = y at h1 r0 r1 r2
  have hy1 : y 0 ^ 2 + y 1 ^ 2 = δ ^ 2 := by
    rw [r0, r1]
    have : (δ / w * x 0) ^ 2 + (δ / w * x 1) ^ 2 = (δ / w) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
    rw [this, ← hwsq]; field_simp
  have hy2 : |y 2| < ε := by rw [r2]; exact hx2
  have hy2s : y 2 ^ 2 < δ ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (by linarith) (abs_nonneg _) two_ne_zero
  have hyn : ‖y‖ < 2 * δ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [e3_norm_sq, hy1]; linarith
  have h3 := (squeezeField_inner (B₀ := 1) hδ ha hε hχ hyn).2
  obtain ⟨x0, x1, -⟩ := squeezeMap_apply δ a ε χ x
  obtain ⟨y0, y1, -⟩ := squeezeMap_apply δ a ε χ y
  have h4 : squeezeMap δ a ε χ y 0 ^ 2 + squeezeMap δ a ε χ y 1 ^ 2 ≤ squeezeMap δ a ε χ x 0 ^ 2 + squeezeMap δ a ε χ x 1 ^ 2 := by
    have h5 := pow_le_pow_left₀ (mul_nonneg hs0.le (Real.sqrt_nonneg _)) h1 2
    have h5' := mul_le_mul_of_nonneg_right h5 hwp.le
    rw [x0, x1, y0, y1, r0, r1]
    calc _ = (δ / w * √(squeezeRatio δ a ε χ y)) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ ≤ _ := h5'
      _ = _ := by ring
  have h6 : discPot a ε y ≤ 1 / δ := by
    unfold discPot
    rw [one_div]
    apply inv_anti₀ hδ
    apply Real.le_sqrt_of_sq_le
    unfold discSq; rw [hy1]; linarith [sq_nonneg (discHeight a ε y)]
  have h7 : discHeight a ε y * discPot a ε y ≤ (a + 2 * ε) * (1 / δ) :=
    mul_le_mul (discHeight_layer hε hy2) h6 (inv_nonneg.2 (Real.sqrt_nonneg _)) (by positivity)
  have h8 : δ ^ 2 * (1 - (a + 2 * ε) / δ) ≤ δ ^ 2 * (1 - discHeight a ε y * discPot a ε y) := by
    apply mul_le_mul_of_nonneg_left _ hδ2.le
    rw [mul_one_div] at h7; linarith
  linarith

/-- The potential is large at the points of the layer whose label is small. -/
theorem discPot_lower {δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (haδ : a < δ / 4) (hε : 0 < ε) (hεa : ε ≤ a)
    {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) {x : E3} (hx2 : |x 2| < ε)
    (hlab : squeezeMap δ a ε χ x 0 ^ 2 + squeezeMap δ a ε χ x 1 ^ 2 < δ ^ 2 * (1 - (a + 2 * ε) / δ)) :
    (1 - (squeezeMap δ a ε χ x 0 ^ 2 + squeezeMap δ a ε χ x 1 ^ 2) / δ ^ 2) / (a + 2 * ε) ≤ discPot a ε x := by
  have hw := horizontal_lt hδ ha haδ hε hεa hχ hx2 hlab
  have hx2s : x 2 ^ 2 < δ ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (by linarith) (abs_nonneg _) two_ne_zero
  have hxn : ‖x‖ < 2 * δ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [e3_norm_sq]; linarith [sq_nonneg δ]
  have h3 := (squeezeField_inner (B₀ := 1) hδ ha hε hχ hxn).2
  have hpot : 0 < discPot a ε x := inv_pos.2 (discR_pos ha x)
  rw [h3, div_le_iff₀ (by positivity)]
  have h9 : 1 - δ ^ 2 * (1 - discHeight a ε x * discPot a ε x) / δ ^ 2 = discHeight a ε x * discPot a ε x := by
    field_simp; ring
  rw [h9, mul_comm (discPot a ε x)]
  exact mul_le_mul_of_nonneg_right (discHeight_layer hε hx2) hpot.le

/-- The profile of the disk, integrated over the plane. -/
theorem integral_disc_profile {δ θ : ℝ} (hδ : 0 < δ) (h0 : 0 < θ) (h1 : θ < 1) :
    Integrable (fun ξ : E2 => (Iio (δ * √(1 - θ))).indicator (fun y : ℝ => 1 - y ^ 2 / δ ^ 2) ‖ξ‖) ∧
      ∫ ξ : E2, (Iio (δ * √(1 - θ))).indicator (fun y : ℝ => 1 - y ^ 2 / δ ^ 2) ‖ξ‖ = Real.pi * δ ^ 2 / 2 * (1 - θ ^ 2) := by
  have hs : 0 < √(1 - θ) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(1 - θ) ^ 2 = 1 - θ := Real.sq_sqrt (by linarith)
  set b := δ * √(1 - θ) with hb
  have hb0 : 0 < b := by positivity
  have hdim : Module.finrank ℝ E2 - 1 = 1 := by simp
  have hfun : (fun y : ℝ => y ^ (Module.finrank ℝ E2 - 1) • (Iio b).indicator (fun y : ℝ => 1 - y ^ 2 / δ ^ 2) y) =
      (Iio b).indicator fun y => y - y ^ 3 / δ ^ 2 := by
    funext y
    rw [hdim, pow_one, smul_eq_mul]
    by_cases hy : y ∈ Iio b
    · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  have hcont : Continuous fun y : ℝ => y - y ^ 3 / δ ^ 2 := by fun_prop
  constructor
  · rw [integrable_fun_norm_addHaar volume (f := (Iio b).indicator (fun y : ℝ => 1 - y ^ 2 / δ ^ 2)), hfun, IntegrableOn,
      integrable_indicator_iff measurableSet_Iio, IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    exact (hcont.integrableOn_Icc (a := 0) (b := b)).mono_set Ioo_subset_Icc_self
  · rw [integral_fun_norm_addHaar volume ((Iio b).indicator (fun y : ℝ => 1 - y ^ 2 / δ ^ 2)), hfun,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb0.le]
    have h3 : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
      simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]
    have h4 : ∫ y in (0 : ℝ)..b, (y - y ^ 3 / δ ^ 2) = b ^ 2 / 2 - b ^ 4 / 4 / δ ^ 2 := by
      have hd : ∀ y ∈ uIcc 0 b, HasDerivAt (fun y : ℝ => y ^ 2 / 2 - y ^ 4 / 4 / δ ^ 2) (y - y ^ 3 / δ ^ 2) y := by
        intro y _
        refine (((hasDerivAt_pow 2 y).div_const 2).sub (((hasDerivAt_pow 4 y).div_const 4).div_const (δ ^ 2))).congr_deriv ?_
        simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
      simp
    rw [h3, h4]
    have h5 : b ^ 2 = δ ^ 2 * (1 - θ) := by rw [hb, mul_pow, hsq]
    have h6 : b ^ 4 = δ ^ 4 * (1 - θ) ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, h5]; ring
    rw [h5, h6]
    simp
    field_simp
    ring

/-- The gas over `S` in the layer. -/
def rhoIn (B₀ δ a ε : ℝ) (χ : ℝ → ℝ) (m : E2 → ℝ) (S : Set E2) (x : E3) : ℝ :=
  {x : E3 | (planeEquiv.symm (squeezeMap δ a ε χ x)).1 ∈ S ∧ |x 2| < ε}.indicator
    (fun x => m (planeEquiv.symm (squeezeMap δ a ε χ x)).1 * (2 * ε)⁻¹ * squeezeField B₀ δ a ε χ x 2) x

/-- The other gas, far above. -/
def rhoOut (B₀ δ : ℝ) (m : E2 → ℝ) (S : Set E2) (x : E3) : ℝ :=
  {x : E3 | (planeEquiv.symm x).1 ∉ S ∧ 5 * δ ≤ x 2 ∧ x 2 ≤ 5 * δ + B₀ * m (planeEquiv.symm x).1}.indicator (fun _ => 1) x

theorem overPoint_apply (ξ : E2) (z : ℝ) : overPoint ξ z 0 = ξ 0 ∧ overPoint ξ z 1 = ξ 1 ∧ overPoint ξ z 2 = z := by
  simp [overPoint]

theorem planeEquiv_symm_overPoint (ξ : E2) (z : ℝ) : planeEquiv.symm (overPoint ξ z) = (ξ, z) := by
  rw [MeasurableEquiv.symm_apply_eq, planeEquiv_apply]

theorem lintegral_ofReal_const_indicator {c : ℝ} (hc : 0 ≤ c) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ ζ, ENNReal.ofReal (c * s.indicator (fun _ => (1 : ℝ)) ζ) = ENNReal.ofReal c * volume s := by
  have h : ∀ ζ, ENNReal.ofReal (c * s.indicator (fun _ => (1 : ℝ)) ζ) = ENNReal.ofReal c * s.indicator 1 ζ := by
    intro ζ
    rw [ENNReal.ofReal_mul hc]
    by_cases hz : ζ ∈ s <;> simp [hz]
  simp only [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hs]

/-- The gas on the lines over the set `S` is put into the layer `|z| < ε` of the squeezed field, the gas of the other lines far above it. -/
theorem squeezed_state {G B₀ δ a ε lam₁ Λ : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) (hδ : 0 < δ) (ha : 0 < a) (haδ : a < δ / 4) (hε : 0 < ε) (hεa : ε ≤ a)
    (hlam : 0 < lam₁) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ) (hmm : Measurable m) (hm : Integrable m)
    {S : Set E2} (hS : MeasurableSet S) (hball : S ⊆ Metric.ball 0 δ) (hlow : ∀ ξ ∈ S, lam₁ * muCrit G ≤ m ξ) (hup : ∀ ξ ∈ S, m ξ ≤ Λ) :
    ∃ ρ : E3 → ℝ, InLoadClass B₀ m ρ (squeezeField B₀ δ a ε χ) ∧
      lam₁ * muCrit G * B₀ / (a + 2 * ε) *
          (Real.pi * δ ^ 2 / 2 * (1 - (a + 2 * ε) / δ) ^ 2 - (volume.real (Metric.ball (0 : E2) δ) - volume.real S)) ≤
        ∫ x, ρ x * discPot a ε x := by
  obtain ⟨X, hX, hY, h₁, h₂, h₃, hB, hdetY⟩ := squeezeMap_deformation hB₀ hδ ha hε hχ
  obtain ⟨hdef, hdp, hreg, -⟩ := smooth_deformation_facts hB₀ hX hY h₁ h₂ ⟨_, h₃⟩ hB
  obtain ⟨Ψ, hΨ, -⟩ := flow_facts hreg
  have hBv := squeezeField_vertical_pos (B₀ := B₀) hB₀ hδ ha hε hχ
  obtain ⟨CB, hCB⟩ := hreg.bounded
  have hBcont : Continuous (squeezeField B₀ δ a ε χ) := by
    obtain ⟨K, hK⟩ := hreg.lipschitz; exact hK.continuous
  set Y := squeezeMap δ a ε χ with hYdef
  set B := squeezeField B₀ δ a ε χ with hBdef
  have hY2 : ∀ x, Y x 2 = x 2 := fun x => (squeezeMap_apply δ a ε χ x).2.2
  have hX2 : ∀ a', X a' 2 = a' 2 := fun a' => by rw [← hY2 (X a'), h₁ a']
  have hJ : ∀ a', B (X a') 2 * (fderiv ℝ X a').det = B₀ := by
    intro a'
    have h3 := congrArg ContinuousLinearMap.det (inverse_comp hX hY h₁ a')
    have h4 : (fderiv ℝ Y (X a')).det * (fderiv ℝ X a').det = 1 := by
      simpa [ContinuousLinearMap.det] using h3
    rw [hdetY (X a')] at h4
    field_simp at h4
    exact h4
  -- the density
  set ρ : E3 → ℝ := fun x => rhoIn B₀ δ a ε χ m S x + rhoOut B₀ δ m S x with hρdef
  have hin0 : ∀ x, 0 ≤ rhoIn B₀ δ a ε χ m S x := fun x =>
    indicator_nonneg (fun y _ => mul_nonneg (mul_nonneg (hm₀ _) (by positivity)) (hBv y).le) x
  have hout0 : ∀ x, 0 ≤ rhoOut B₀ δ m S x := fun x => indicator_nonneg (fun y _ => zero_le_one) x
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => add_nonneg (hin0 x) (hout0 x)
  have hmlab : Measurable fun x : E3 => (planeEquiv.symm (Y x)).1 :=
    measurable_fst.comp (planeEquiv.symm.measurable.comp hY.continuous.measurable)
  have hmpl : Measurable fun x : E3 => (planeEquiv.symm x).1 := measurable_fst.comp planeEquiv.symm.measurable
  have hmc2 : Measurable fun x : E3 => x 2 := (contDiff_coord 2).continuous.measurable
  have hρm : Measurable ρ := by
    refine Measurable.add ?_ ?_
    · refine Measurable.indicator ?_ ((hmlab hS).inter (measurableSet_lt hmc2.abs measurable_const))
      exact ((hmm.comp hmlab).mul_const _).mul ((contDiff_coord 2).continuous.measurable.comp hBcont.measurable)
    · exact Measurable.indicator measurable_const ((hmpl hS).compl.inter ((measurableSet_le measurable_const hmc2).inter
        (measurableSet_le hmc2 (((hmm.comp hmpl).const_mul B₀).const_add _))))
  have hρb : ∀ x, ρ x ≤ |Λ| * (2 * ε)⁻¹ * CB + 1 := by
    intro x
    refine add_le_add ?_ ?_
    · have hCB0 : 0 ≤ CB := (norm_nonneg _).trans (hCB 0)
      unfold rhoIn
      by_cases hy : x ∈ {x : E3 | (planeEquiv.symm (squeezeMap δ a ε χ x)).1 ∈ S ∧ |x 2| < ε}
      · rw [indicator_of_mem hy]
        have h1 : m (planeEquiv.symm (squeezeMap δ a ε χ x)).1 ≤ |Λ| := (hup _ hy.1).trans (le_abs_self _)
        have h2 : B x 2 ≤ CB := (le_abs_self _).trans ((abs_coord_le 2 _).trans (hCB x))
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (hBv x).le (by positivity)
      · rw [indicator_of_notMem hy]; positivity
    · unfold rhoOut
      by_cases hy : x ∈ {x : E3 | (planeEquiv.symm x).1 ∉ S ∧ 5 * δ ≤ x 2 ∧ x 2 ≤ 5 * δ + B₀ * m (planeEquiv.symm x).1}
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]; exact zero_le_one
  -- the density pulled back
  have hpullS : ∀ ξ ∈ S, ∀ ζ, ρ (X (overPoint ξ ζ)) * (fderiv ℝ X (overPoint ξ ζ)).det =
      (B₀ * m ξ * (2 * ε)⁻¹) * (Ioo (-ε) ε).indicator (fun _ => (1 : ℝ)) ζ := by
    intro ξ hξ ζ
    have hz : X (overPoint ξ ζ) 2 = ζ := by rw [hX2]; exact (overPoint_apply ξ ζ).2.2
    have hlab : (planeEquiv.symm (squeezeMap δ a ε χ (X (overPoint ξ ζ)))).1 = ξ := by
      rw [← hYdef, h₁, planeEquiv_symm_overPoint]
    have ho : rhoOut B₀ δ m S (X (overPoint ξ ζ)) = 0 := by
      apply indicator_of_notMem
      rintro ⟨h4, h5, -⟩
      rw [hz] at h5
      have h6 : 3 * δ ≤ ‖overPoint ξ ζ‖ := by
        have := abs_coord_le 2 (overPoint ξ ζ)
        rw [(overPoint_apply ξ ζ).2.2] at this
        linarith [le_abs_self ζ]
      rw [h₃ _ h6, planeEquiv_symm_overPoint] at h4
      exact h4 hξ
    simp only [hρdef, ho, add_zero, rhoIn]
    by_cases hζ : ζ ∈ Ioo (-ε) ε
    · have hmem : X (overPoint ξ ζ) ∈ {x : E3 | (planeEquiv.symm (squeezeMap δ a ε χ x)).1 ∈ S ∧ |x 2| < ε} :=
        ⟨by rw [hlab]; exact hξ, by rw [hz]; exact abs_lt.2 hζ⟩
      rw [indicator_of_mem hζ, indicator_of_mem hmem, hlab, mul_one, mul_assoc, hJ]
      ring
    · rw [indicator_of_notMem hζ, indicator_of_notMem, zero_mul, mul_zero]
      rintro ⟨-, h5⟩
      rw [hz] at h5
      exact hζ (abs_lt.1 h5)
  have hpullC : ∀ ξ ∉ S, ∀ ζ, ρ (X (overPoint ξ ζ)) * (fderiv ℝ X (overPoint ξ ζ)).det =
      1 * (Icc (5 * δ) (5 * δ + B₀ * m ξ)).indicator (fun _ => (1 : ℝ)) ζ := by
    intro ξ hξ ζ
    have hz : X (overPoint ξ ζ) 2 = ζ := by rw [hX2]; exact (overPoint_apply ξ ζ).2.2
    have hlab : (planeEquiv.symm (squeezeMap δ a ε χ (X (overPoint ξ ζ)))).1 = ξ := by
      rw [← hYdef, h₁, planeEquiv_symm_overPoint]
    have hi : rhoIn B₀ δ a ε χ m S (X (overPoint ξ ζ)) = 0 := by
      apply indicator_of_notMem
      rintro ⟨h4, -⟩
      rw [hlab] at h4
      exact hξ h4
    simp only [hρdef, hi, zero_add, rhoOut, one_mul]
    by_cases hζ : 5 * δ ≤ ζ
    · have h7 : 3 * δ < ‖overPoint ξ ζ‖ := by
        have := abs_coord_le 2 (overPoint ξ ζ)
        rw [(overPoint_apply ξ ζ).2.2] at this
        linarith [le_abs_self ζ]
      rw [h₃ _ h7.le, fderiv_id_of_far h₃ h7]
      have hd1 : (ContinuousLinearMap.id ℝ E3).det = 1 := by simp [ContinuousLinearMap.det]
      rw [hd1, mul_one]
      by_cases hζ2 : ζ ≤ 5 * δ + B₀ * m ξ
      · rw [indicator_of_mem (show ζ ∈ Icc _ _ from ⟨hζ, hζ2⟩), indicator_of_mem]
        exact ⟨by rw [planeEquiv_symm_overPoint]; exact hξ, by rw [(overPoint_apply ξ ζ).2.2]; exact hζ,
          by rw [(overPoint_apply ξ ζ).2.2, planeEquiv_symm_overPoint]; exact hζ2⟩
      · rw [indicator_of_notMem (show ζ ∉ Icc _ _ from fun h => hζ2 h.2), indicator_of_notMem]
        rintro ⟨-, -, h8⟩
        rw [(overPoint_apply ξ ζ).2.2, planeEquiv_symm_overPoint] at h8
        exact hζ2 h8
    · rw [indicator_of_notMem (show ζ ∉ Icc _ _ from fun h => hζ h.1), indicator_of_notMem, zero_mul]
      rintro ⟨-, h8, -⟩
      rw [hz] at h8
      exact hζ h8
  have hline : ∀ ξ, ∫⁻ ζ, ENNReal.ofReal (ρ (X (overPoint ξ ζ)) * (fderiv ℝ X (overPoint ξ ζ)).det) = ENNReal.ofReal (B₀ * m ξ) := by
    intro ξ
    by_cases hξ : ξ ∈ S
    · simp only [hpullS ξ hξ]
      have h0 : 0 ≤ B₀ * m ξ * (2 * ε)⁻¹ := mul_nonneg (mul_nonneg hB₀.le (hm₀ ξ)) (by positivity)
      rw [lintegral_ofReal_const_indicator h0 measurableSet_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul h0]
      congr 1; field_simp; ring
    · simp only [hpullC ξ hξ]
      rw [lintegral_ofReal_const_indicator zero_le_one measurableSet_Icc, Real.volume_Icc, ENNReal.ofReal_one, one_mul]
      congr 1; ring
  have hJc : Continuous fun a' => (fderiv ℝ X a').det := (contDiff_det (hX.fderiv_right (by simp))).continuous
  have hρi : Integrable ρ := by
    refine ⟨hρm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hρ0)]
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
      (fun a _ => (hX.differentiable (by simp) a).hasFDerivAt.hasFDerivWithinAt) h₁.injective.injOn (fun x => ENNReal.ofReal (ρ x))
    rw [image_univ, h₂.surjective.range_eq, Measure.restrict_univ] at h1
    have h2 : ∀ a', ENNReal.ofReal |(fderiv ℝ X a').det| * ENNReal.ofReal (ρ (X a')) = ENNReal.ofReal (ρ (X a') * (fderiv ℝ X a').det) := by
      intro a'
      rw [abs_of_pos (hdp a'), ← ENNReal.ofReal_mul (hdp a').le, mul_comm]
    simp only [h2] at h1
    have h3 : Measurable fun a' => ENNReal.ofReal (ρ (X a') * (fderiv ℝ X a').det) :=
      ((hρm.comp hX.continuous.measurable).mul hJc.measurable).ennreal_ofReal
    rw [h1, lintegral_overPoint _ h3.aemeasurable]
    simp only [hline]
    rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ => mul_nonneg hB₀.le (hm₀ ξ))]
    exact (hm.const_mul B₀).2
  refine ⟨ρ, ⟨⟨hρ0, hρi, memLp_six_fifths_of_bounded hρi hρ0 hρb⟩, X, Y, hX, hY, h₁, h₂, ⟨_, h₃⟩, hB, Ψ, hΨ, Eventually.of_forall fun ξ => ?_⟩, ?_⟩
  · rw [massPerFlux_vertical hB₀ hX hY h₁ h₂ ⟨_, h₃⟩ hB hΨ hρ0 ξ 0, hline, ← ENNReal.ofReal_mul (inv_pos.2 hB₀).le]
    congr 1; field_simp
  -- the lower bound
  have hpotpos : ∀ x, 0 < discPot a ε x := fun x => inv_pos.2 (discR_pos ha x)
  obtain ⟨Cp, hCp⟩ := discPot_decay ha hε
  have hpotb : ∀ x, ‖discPot a ε x‖ ≤ |Cp| := fun x => by
    rw [Real.norm_eq_abs]
    refine (hCp x).1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self Cp, abs_nonneg Cp, norm_nonneg x]
  have hint : Integrable fun x => ρ x * discPot a ε x :=
    hρi.mul_bdd (discField_smooth ha hε).2.continuous.aestronglyMeasurable (Eventually.of_forall hpotb)
  obtain ⟨hint2, hcv⟩ := deformation_integral hdef (fun x => ρ x * discPot a ε x)
  replace hint2 := hint2.1 hint
  set τ := a + 2 * ε with hτ
  have hτ0 : 0 < τ := by positivity
  have hθ1 : τ / δ < 1 := by rw [div_lt_one hδ]; linarith
  have hθ0 : 0 < τ / δ := by positivity
  have hμ : 0 < muCrit G := by unfold muCrit; positivity
  obtain ⟨hp1, hp2⟩ := integral_disc_profile hδ hθ0 hθ1
  set prof : E2 → ℝ := fun ξ => (Iio (δ * √(1 - τ / δ))).indicator (fun y : ℝ => 1 - y ^ 2 / δ ^ 2) ‖ξ‖ with hprof
  have hvb : volume (Metric.ball (0 : E2) δ) ≠ ⊤ := measure_ball_lt_top.ne
  have hvS : volume S ≠ ⊤ := ne_top_of_le_ne_top hvb (measure_mono hball)
  set f₂ : E2 → ℝ := fun ξ => prof ξ - (Metric.ball (0 : E2) δ).indicator (fun _ => (1 : ℝ)) ξ + S.indicator (fun _ => (1 : ℝ)) ξ with hf₂
  have hib : Integrable ((Metric.ball (0 : E2) δ).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (integrableOn_const hvb)
  have hiS : Integrable (S.indicator (fun _ => (1 : ℝ))) := (integrable_indicator_iff hS).2 (integrableOn_const hvS)
  have hf₂i : Integrable f₂ := (hp1.sub hib).add hiS
  have hf₂v : ∫ ξ, f₂ ξ = Real.pi * δ ^ 2 / 2 * (1 - (τ / δ) ^ 2) - volume.real (Metric.ball (0 : E2) δ) + volume.real S := by
    have e1 : ∫ ξ, f₂ ξ = (∫ ξ, (prof ξ - (Metric.ball (0 : E2) δ).indicator (fun _ => (1 : ℝ)) ξ)) + ∫ ξ, S.indicator (fun _ => (1 : ℝ)) ξ :=
      integral_add (hp1.sub hib) hiS
    have e2 : ∫ ξ, (prof ξ - (Metric.ball (0 : E2) δ).indicator (fun _ => (1 : ℝ)) ξ) = (∫ ξ, prof ξ) - ∫ ξ, (Metric.ball (0 : E2) δ).indicator (fun _ => (1 : ℝ)) ξ :=
      integral_sub hp1 hib
    rw [e1, e2, hp2, integral_indicator Metric.isOpen_ball.measurableSet, integral_indicator hS]
    simp
  set f₁ : ℝ → ℝ := (Ioo (-ε) ε).indicator (fun _ => (1 : ℝ)) with hf₁
  have hf₁i : Integrable f₁ := (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have hf₁v : ∫ ζ, f₁ ζ = 2 * ε := by
    rw [hf₁, integral_indicator measurableSet_Ioo]
    simp [Measure.real]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  set c := B₀ * (lam₁ * muCrit G) * (2 * ε)⁻¹ / τ with hc
  have hc0 : 0 < c := by positivity
  have hlowint : Integrable (fun p : E2 × ℝ => (c * f₂ p.1) * f₁ p.2) (volume.prod volume) := (hf₂i.const_mul c).mul_prod hf₁i
  have hupint : Integrable (fun p : E2 × ℝ => (fderiv ℝ X (planeEquiv p)).det • (ρ (X (planeEquiv p)) * discPot a ε (X (planeEquiv p)))) (volume.prod volume) :=
    (measurePreserving_planeEquiv.integrable_comp_emb planeEquiv.measurableEmbedding).2 hint2
  have hmain : ∀ p : E2 × ℝ, (c * f₂ p.1) * f₁ p.2 ≤ (fderiv ℝ X (planeEquiv p)).det • (ρ (X (planeEquiv p)) * discPot a ε (X (planeEquiv p))) := by
    rintro ⟨ξ, ζ⟩
    rw [planeEquiv_apply, smul_eq_mul]
    simp only
    have hnn : 0 ≤ (fderiv ℝ X (overPoint ξ ζ)).det * (ρ (X (overPoint ξ ζ)) * discPot a ε (X (overPoint ξ ζ))) :=
      mul_nonneg (hdp _).le (mul_nonneg (hρ0 _) (hpotpos _).le)
    by_cases hζ : ζ ∈ Ioo (-ε) ε
    swap
    · rw [hf₁, indicator_of_notMem hζ, mul_zero]; exact hnn
    rw [hf₁, indicator_of_mem hζ, mul_one]
    have hprof1 : prof ξ ≤ 1 := by
      simp only [hprof]
      by_cases hb : ‖ξ‖ ∈ Iio (δ * √(1 - τ / δ))
      · rw [indicator_of_mem hb]
        have : 0 ≤ ‖ξ‖ ^ 2 / δ ^ 2 := by positivity
        linarith
      · rw [indicator_of_notMem hb]; exact zero_le_one
    by_cases hξ : ξ ∈ S
    · have e0 : f₂ ξ = prof ξ := by
        rw [hf₂]; simp only [indicator_of_mem hξ, indicator_of_mem (hball hξ)]; ring
      rw [e0]
      have e1 : (fderiv ℝ X (overPoint ξ ζ)).det * (ρ (X (overPoint ξ ζ)) * discPot a ε (X (overPoint ξ ζ))) =
          (B₀ * m ξ * (2 * ε)⁻¹) * discPot a ε (X (overPoint ξ ζ)) := by
        have := hpullS ξ hξ ζ
        rw [hf₁, indicator_of_mem hζ, mul_one] at this
        rw [← this]; ring
      by_cases hb : ‖ξ‖ < δ * √(1 - τ / δ)
      · have e2 : prof ξ = 1 - ‖ξ‖ ^ 2 / δ ^ 2 := by rw [hprof]; exact indicator_of_mem (show ‖ξ‖ ∈ Iio _ from hb) _
        have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hlabx : squeezeMap δ a ε χ (X (overPoint ξ ζ)) 0 ^ 2 + squeezeMap δ a ε χ (X (overPoint ξ ζ)) 1 ^ 2 = ‖ξ‖ ^ 2 := by
          rw [← hYdef, h₁, (overPoint_apply ξ ζ).1, (overPoint_apply ξ ζ).2.1, hn]
        have hb2 : ‖ξ‖ ^ 2 < δ ^ 2 * (1 - τ / δ) := by
          have := pow_lt_pow_left₀ hb (norm_nonneg _) two_ne_zero
          rwa [mul_pow, Real.sq_sqrt (by linarith)] at this
        have h9 := discPot_lower hδ ha haδ hε hεa hχ (x := X (overPoint ξ ζ))
          (by rw [hX2, (overPoint_apply ξ ζ).2.2]; exact abs_lt.2 hζ) (by rw [hlabx]; exact hb2)
        rw [hlabx] at h9
        have h10 : 0 ≤ (1 - ‖ξ‖ ^ 2 / δ ^ 2) / τ := by
          apply div_nonneg _ hτ0.le
          rw [sub_nonneg, div_le_one (by positivity)]
          have : δ ^ 2 * (1 - τ / δ) ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
          linarith
        rw [e1, e2, hc]
        have h11 : B₀ * (lam₁ * muCrit G) * (2 * ε)⁻¹ ≤ B₀ * m ξ * (2 * ε)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlow ξ hξ) hB₀.le) (by positivity)
        calc _ = (B₀ * (lam₁ * muCrit G) * (2 * ε)⁻¹) * ((1 - ‖ξ‖ ^ 2 / δ ^ 2) / τ) := by ring
          _ ≤ _ := mul_le_mul h11 h9 h10 (mul_nonneg (mul_nonneg hB₀.le (hm₀ ξ)) (by positivity))
      · have e2 : prof ξ = 0 := by rw [hprof]; exact indicator_of_notMem (show ‖ξ‖ ∉ Iio _ from hb) _
        rw [e2, mul_zero]; exact hnn
    · refine le_trans ?_ hnn
      apply mul_nonpos_of_nonneg_of_nonpos hc0.le
      rw [hf₂]; simp only [indicator_of_notMem hξ, add_zero]
      by_cases hb : ξ ∈ Metric.ball (0 : E2) δ
      · rw [indicator_of_mem hb]; linarith
      · rw [indicator_of_notMem hb, sub_zero]
        apply le_of_eq
        rw [hprof]
        apply indicator_of_notMem
        intro h12
        apply hb
        rw [Metric.mem_ball, dist_zero_right]
        refine lt_of_lt_of_le h12 ?_
        have : √(1 - τ / δ) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; linarith⟩
        nlinarith
  have hfin := integral_mono hlowint hupint hmain
  rw [integral_prod_mul (fun ξ => c * f₂ ξ) f₁, integral_const_mul, hf₁v, hf₂v] at hfin
  have h13 := measurePreserving_planeEquiv.integral_comp' (fun a' => (fderiv ℝ X a').det • (ρ (X a') * discPot a ε (X a')))
  rw [← Measure.volume_eq_prod, h13, ← hcv] at hfin
  refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (?_ : Real.pi * δ ^ 2 / 2 * (1 - τ / δ) ^ 2 -
    (volume.real (Metric.ball (0 : E2) δ) - volume.real S) ≤ Real.pi * δ ^ 2 / 2 * (1 - (τ / δ) ^ 2) - volume.real (Metric.ball (0 : E2) δ) + volume.real S)
    (by positivity : 0 ≤ c * (2 * ε)))) (le_of_eq_of_le ?_ hfin)
  · rw [hc]; field_simp
  · have h14 : Real.pi * δ ^ 2 / 2 * (1 - τ / δ) ^ 2 ≤ Real.pi * δ ^ 2 / 2 * (1 - (τ / δ) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  · ring


end MagneticThreshold

end
