/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The load of the lines of the explicit field -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma discHeight_pos {a ε : ℝ} (ha : 0 < a) (y : E3) :
    0 < discHeight a ε y := by
  unfold discHeight
  positivity

private lemma discSq_pos {a ε : ℝ} (ha : 0 < a) (y : E3) :
    0 < discSq a ε y := by
  have ht : 0 < discHeight a ε y := discHeight_pos ha y
  unfold discSq
  positivity

private lemma discField_apply_zero (a ε : ℝ) (y : E3) :
    discField a ε y 0 = ((√(discSq a ε y)) ^ 3)⁻¹ * (y 2 / √(y 2 ^ 2 + ε ^ 2) * y 0) := by
  rw [discField, PiLp.smul_apply, smul_eq_mul]; rfl

private lemma discField_apply_one (a ε : ℝ) (y : E3) :
    discField a ε y 1 = ((√(discSq a ε y)) ^ 3)⁻¹ * (y 2 / √(y 2 ^ 2 + ε ^ 2) * y 1) := by
  rw [discField, PiLp.smul_apply, smul_eq_mul]; rfl

private lemma discField_apply_two (a ε : ℝ) (y : E3) :
    discField a ε y 2 = ((√(discSq a ε y)) ^ 3)⁻¹ * discHeight a ε y := by
  rw [discField, PiLp.smul_apply, smul_eq_mul]; rfl

private lemma discLabel_apply_zero (a ε : ℝ) (y : E3) :
    discLabel a ε y 0 = y 0 / discHeight a ε y := rfl

private lemma discLabel_apply_one (a ε : ℝ) (y : E3) :
    discLabel a ε y 1 = y 1 / discHeight a ε y := rfl

private lemma overPoint_apply_zero (u : E2) (z : ℝ) : overPoint u z 0 = u 0 := rfl
private lemma overPoint_apply_one (u : E2) (z : ℝ) : overPoint u z 1 = u 1 := rfl
private lemma overPoint_apply_two (u : E2) (z : ℝ) : overPoint u z 2 = z := rfl

private lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_E3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma discSq_eq {a ε : ℝ} (ha : 0 < a) (y : E3) :
    discSq a ε y = discHeight a ε y ^ 2 * (1 + ‖discLabel a ε y‖ ^ 2) := by
  have ht : discHeight a ε y ≠ 0 := (discHeight_pos ha y).ne'
  rw [norm_sq_E2, discLabel_apply_zero, discLabel_apply_one, discSq]
  field_simp <;> ring

private def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun v => by
      rw [one_mul]
      have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := norm_sq_E3 v
      have hle : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
        fin_cases i
        · change v 0 ^ 2 ≤ ‖v‖ ^ 2; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
        · change v 1 ^ 2 ≤ ‖v‖ ^ 2; nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
        · change v 2 ^ 2 ≤ ‖v‖ ^ 2; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using hle
      change ‖v i‖ ≤ ‖v‖
      nlinarith [norm_nonneg (v i), norm_nonneg v])

private lemma hasDerivAt_coord {B : E3 → E3} {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    (i : Fin 3) (x : E3) (σ : ℝ) :
    HasDerivAt (fun t => Ψ t x i) (B (Ψ σ x) i) σ :=
  (coordCLM i).hasFDerivAt.comp_hasDerivAt σ (hΨ.deriv σ x)

private lemma hasDerivAt_discHeight_flow {a ε : ℝ} (hε : 0 < ε) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow (discField a ε) Ψ) (x : E3) (σ : ℝ) :
    HasDerivAt (fun τ => discHeight a ε (Ψ τ x))
      (Ψ σ x 2 / √(Ψ σ x 2 ^ 2 + ε ^ 2) * discField a ε (Ψ σ x) 2) σ := by
  have hz : HasDerivAt (fun τ => Ψ τ x 2) (discField a ε (Ψ σ x) 2) σ :=
    hasDerivAt_coord hΨ 2 x σ
  have hz2 : HasDerivAt (fun τ => Ψ τ x 2 ^ 2 + ε ^ 2)
      (2 * Ψ σ x 2 * discField a ε (Ψ σ x) 2) σ := by
    refine ((hz.pow 2).add_const (ε ^ 2)).congr_deriv ?_
    norm_num <;> ring
  have hpos : Ψ σ x 2 ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun τ => √(Ψ τ x 2 ^ 2 + ε ^ 2))
      (Ψ σ x 2 / √(Ψ σ x 2 ^ 2 + ε ^ 2) * discField a ε (Ψ σ x) 2) σ := by
    refine (hz2.sqrt hpos).congr_deriv ?_
    have hs : √(Ψ σ x 2 ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp <;> ring
  exact hsqrt.const_add a

private lemma discLabel_flow {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow (discField a ε) Ψ) (x : E3) (σ : ℝ) :
    discLabel a ε (Ψ σ x) = discLabel a ε x := by
  have h0 : ∀ τ, HasDerivAt (fun s => Ψ s x 0 / discHeight a ε (Ψ s x)) 0 τ := by
    intro τ
    have hx0 := hasDerivAt_coord hΨ 0 x τ
    have ht := hasDerivAt_discHeight_flow hε hΨ x τ
    have ht0 : discHeight a ε (Ψ τ x) ≠ 0 := (discHeight_pos ha _).ne'
    refine (hx0.div ht ht0).congr_deriv ?_
    rw [discField_apply_zero, discField_apply_two]
    ring
  have h1 : ∀ τ, HasDerivAt (fun s => Ψ s x 1 / discHeight a ε (Ψ s x)) 0 τ := by
    intro τ
    have hx1 := hasDerivAt_coord hΨ 1 x τ
    have ht := hasDerivAt_discHeight_flow hε hΨ x τ
    have ht0 : discHeight a ε (Ψ τ x) ≠ 0 := (discHeight_pos ha _).ne'
    refine (hx1.div ht ht0).congr_deriv ?_
    rw [discField_apply_one, discField_apply_two]
    ring
  have hc0 : Ψ σ x 0 / discHeight a ε (Ψ σ x) = x 0 / discHeight a ε x := by
    simpa [hΨ.zero x] using
      is_const_of_deriv_eq_zero (fun τ => (h0 τ).differentiableAt) (fun τ => (h0 τ).deriv) σ 0
  have hc1 : Ψ σ x 1 / discHeight a ε (Ψ σ x) = x 1 / discHeight a ε x := by
    simpa [hΨ.zero x] using
      is_const_of_deriv_eq_zero (fun τ => (h1 τ).differentiableAt) (fun τ => (h1 τ).deriv) σ 0
  ext i
  fin_cases i
  · exact hc0
  · exact hc1

private lemma discField_two_flow {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow (discField a ε) Ψ) (x : E3) (σ : ℝ) :
    discField a ε (Ψ σ x) 2 =
      ((a + √(Ψ σ x 2 ^ 2 + ε ^ 2)) ^ 2 * (√(1 + ‖discLabel a ε x‖ ^ 2)) ^ 3)⁻¹ := by
  rw [discField_apply_two, discSq_eq ha, discLabel_flow ha hε hΨ x σ]
  have ht : 0 < discHeight a ε (Ψ σ x) := discHeight_pos ha _
  have hsqrt : √(discHeight a ε (Ψ σ x) ^ 2 * (1 + ‖discLabel a ε x‖ ^ 2)) =
      discHeight a ε (Ψ σ x) * √(1 + ‖discLabel a ε x‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.le]
  rw [hsqrt]
  have ht0 : discHeight a ε (Ψ σ x) ≠ 0 := ht.ne'
  have hc0 : √(1 + ‖discLabel a ε x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [discHeight] at ht0 ⊢
  field_simp <;> ring

private lemma strictMono_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t, 0 < f' t) : StrictMono f := by
  intro s t hst
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' hst
    (fun u _ => (hf u).continuousAt.continuousWithinAt)
    (fun u _ => hf u)
  have h1 : 0 < (f t - f s) / (t - s) := hc ▸ hpos c
  have h2 : 0 < t - s := sub_pos.mpr hst
  have h3 : f t - f s = (f t - f s) / (t - s) * (t - s) := (div_mul_cancel₀ _ h2.ne').symm
  nlinarith

/-- A density that is a function `q` of the label times a profile `η` in the height times the vertical field loads the line with the label `c` by
`q c` times the integral of `η`. -/
theorem discField_load {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow (discField a ε) Ψ) {q : E2 → ℝ} (hq : ∀ c, 0 ≤ q c)
    {η : ℝ → ℝ} (hη : Continuous η) (hη₀ : ∀ z, 0 ≤ η z) (hηs : HasCompactSupport η) (x : E3) :
    massPerFlux (fun y => q (discLabel a ε y) * η (y 2) * discField a ε y 2) Ψ x =
      ENNReal.ofReal (q (discLabel a ε x) * ∫ z, η z) := by
  let z : ℝ → ℝ := fun σ => Ψ σ x 2
  let z' : ℝ → ℝ := fun σ => discField a ε (Ψ σ x) 2
  let K : ℝ := (√(1 + ‖discLabel a ε x‖ ^ 2)) ^ 3
  have hK : 0 < K := by
    have : 0 < √(1 + ‖discLabel a ε x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hz : ∀ σ, HasDerivAt z (z' σ) σ := fun σ => hasDerivAt_coord hΨ 2 x σ
  have hz'_eq : ∀ σ, z' σ = ((a + √(z σ ^ 2 + ε ^ 2)) ^ 2 * K)⁻¹ :=
    fun σ => discField_two_flow ha hε hΨ x σ
  have hz_pos : ∀ σ, 0 < z' σ := fun σ => by
    rw [hz'_eq σ]
    positivity
  have hz_mono : StrictMono z := strictMono_of_hasDerivAt_pos hz hz_pos
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun σ => (hz σ).continuousAt
  have hz_above : ∀ M : ℝ, ∃ σ : ℝ, M < z σ := by
    intro M
    by_contra hM
    push_neg at hM
    let B : ℝ := |z 0| + |M|
    let m : ℝ := ((a + √(B ^ 2 + ε ^ 2)) ^ 2 * K)⁻¹
    have hm_pos : 0 < m := by positivity
    let σ : ℝ := max 1 ((M - z 0 + 1) / m)
    have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope z z' hσ_pos
      hz_cont.continuousOn (fun u _ => hz u)
    have hzc_abs : |z c| ≤ B := abs_le.mpr
      ⟨by linarith [hz_mono hc_mem.1, neg_abs_le (z 0), abs_nonneg M],
       by linarith [hM c, le_abs_self M, abs_nonneg (z 0)]⟩
    have hzc_sq : z c ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp hzc_abs]
    have hsqrt_le : √(z c ^ 2 + ε ^ 2) ≤ √(B ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have ht1 : 0 < a + √(z c ^ 2 + ε ^ 2) := by positivity
    have hsq_le : (a + √(z c ^ 2 + ε ^ 2)) ^ 2 ≤ (a + √(B ^ 2 + ε ^ 2)) ^ 2 := by nlinarith
    have hden_le : (a + √(z c ^ 2 + ε ^ 2)) ^ 2 * K ≤ (a + √(B ^ 2 + ε ^ 2)) ^ 2 * K :=
      mul_le_mul_of_nonneg_right hsq_le hK.le
    have hm_le : m ≤ (z σ - z 0) / (σ - 0) := by
      rw [← hc, hz'_eq c]
      exact inv_anti₀ (by positivity) hden_le
    have hmul : m * σ ≤ z σ - z 0 := by
      have := mul_le_mul_of_nonneg_right hm_le hσ_pos.le
      rwa [sub_zero, div_mul_cancel₀ _ hσ_pos.ne'] at this
    have hσ_ge : (M - z 0 + 1) / m ≤ σ := le_max_right _ _
    have hmul2 : M - z 0 + 1 ≤ m * σ := by
      have := mul_le_mul_of_nonneg_left hσ_ge hm_pos.le
      rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
    linarith [hM σ]
  have hz_below : ∀ M : ℝ, ∃ σ : ℝ, z σ < M := by
    intro M
    by_contra hM
    push_neg at hM
    let B : ℝ := |z 0| + |M|
    let m : ℝ := ((a + √(B ^ 2 + ε ^ 2)) ^ 2 * K)⁻¹
    have hm_pos : 0 < m := by positivity
    let σ : ℝ := -max 1 ((z 0 - M + 1) / m)
    have hσ_neg : σ < 0 := by linarith [le_max_left (1 : ℝ) ((z 0 - M + 1) / m)]
    have hσ_pos : 0 < -σ := by linarith
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope z z' hσ_neg
      hz_cont.continuousOn (fun u _ => hz u)
    have hzc_abs : |z c| ≤ B := abs_le.mpr
      ⟨by linarith [hM c, neg_abs_le M, abs_nonneg (z 0)],
       by linarith [hz_mono hc_mem.2, le_abs_self (z 0), abs_nonneg M]⟩
    have hzc_sq : z c ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp hzc_abs]
    have hsqrt_le : √(z c ^ 2 + ε ^ 2) ≤ √(B ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have ht1 : 0 < a + √(z c ^ 2 + ε ^ 2) := by positivity
    have hsq_le : (a + √(z c ^ 2 + ε ^ 2)) ^ 2 ≤ (a + √(B ^ 2 + ε ^ 2)) ^ 2 := by nlinarith
    have hden_le : (a + √(z c ^ 2 + ε ^ 2)) ^ 2 * K ≤ (a + √(B ^ 2 + ε ^ 2)) ^ 2 * K :=
      mul_le_mul_of_nonneg_right hsq_le hK.le
    have hm_le : m ≤ (z 0 - z σ) / (-σ) := by
      rw [← zero_sub σ, ← hc, hz'_eq c]
      exact inv_anti₀ (by positivity) hden_le
    have hmul : m * (-σ) ≤ z 0 - z σ := by
      have := mul_le_mul_of_nonneg_right hm_le hσ_pos.le
      rwa [div_mul_cancel₀ _ hσ_pos.ne'] at this
    have hσ_ge : (z 0 - M + 1) / m ≤ -σ := by
      change (z 0 - M + 1) / m ≤ -(-max 1 ((z 0 - M + 1) / m))
      rw [neg_neg]
      exact le_max_right _ _
    have hmul2 : z 0 - M + 1 ≤ m * (-σ) := by
      have := mul_le_mul_of_nonneg_left hσ_ge hm_pos.le
      rwa [mul_div_cancel₀ _ hm_pos.ne'] at this
    linarith [hM σ]
  have hz_surj : Function.Surjective z := by
    intro y
    obtain ⟨b, hb⟩ := hz_above y
    obtain ⟨a₀, ha₀⟩ := hz_below y
    have hab : a₀ < b := hz_mono.lt_iff_lt.mp (ha₀.trans hb)
    obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc hab.le hz_cont.continuousOn ⟨ha₀.le, hb.le⟩
    exact ⟨σ, hσ⟩
  unfold massPerFlux
  have hrew : ∀ σ : ℝ,
      ENNReal.ofReal (q (discLabel a ε (Ψ σ x)) * η (Ψ σ x 2) * discField a ε (Ψ σ x) 2) =
        ENNReal.ofReal (q (discLabel a ε x)) *
          (ENNReal.ofReal |z' σ| * ENNReal.ofReal (η (z σ))) := by
    intro σ
    rw [discLabel_flow ha hε hΨ x σ]
    have hq0 : 0 ≤ q (discLabel a ε x) := hq _
    have hηz : 0 ≤ η (z σ) := hη₀ _
    have hB : 0 < z' σ := hz_pos σ
    change ENNReal.ofReal (q (discLabel a ε x) * η (z σ) * z' σ) = _
    rw [abs_of_pos hB, mul_assoc, ENNReal.ofReal_mul hq0, ENNReal.ofReal_mul hηz,
      mul_comm (ENNReal.ofReal (η (z σ)))]
  simp_rw [hrew]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun σ _ => (hz σ).hasDerivWithinAt) (fun _ _ _ _ h => hz_mono.injective h)
    (fun u => ENNReal.ofReal (η u))
  rw [image_univ, hz_surj.range_eq, Measure.restrict_univ] at hsub
  rw [← hsub]
  have hη_int : Integrable η := hη.integrable_of_hasCompactSupport hηs
  rw [← ofReal_integral_eq_lintegral_ofReal hη_int (ae_of_all _ hη₀), ← ENNReal.ofReal_mul (hq _)]

private lemma discLabel_overPoint (a ε : ℝ) (u : E2) (z : ℝ) :
    discLabel a ε (overPoint u z) = (a + √(z ^ 2 + ε ^ 2))⁻¹ • u := by
  ext i
  fin_cases i
  · change discLabel a ε (overPoint u z) 0 = ((a + √(z ^ 2 + ε ^ 2))⁻¹ • u) 0
    rw [discLabel_apply_zero, PiLp.smul_apply, smul_eq_mul, discHeight,
      overPoint_apply_zero, overPoint_apply_two, div_eq_inv_mul]
  · change discLabel a ε (overPoint u z) 1 = ((a + √(z ^ 2 + ε ^ 2))⁻¹ • u) 1
    rw [discLabel_apply_one, PiLp.smul_apply, smul_eq_mul, discHeight,
      overPoint_apply_one, overPoint_apply_two, div_eq_inv_mul]

private lemma discField_two_mul_discPot {a ε : ℝ} (ha : 0 < a) (x : E3) :
    discField a ε x 2 * discPot a ε x = discHeight a ε x / discSq a ε x ^ 2 := by
  rw [discField_apply_two, discPot]
  have hsq : 0 < discSq a ε x := discSq_pos ha x
  have hr : √(discSq a ε x) ^ 2 = discSq a ε x := Real.sq_sqrt hsq.le
  have h4 : √(discSq a ε x) ^ 3 * √(discSq a ε x) = discSq a ε x ^ 2 := by
    calc √(discSq a ε x) ^ 3 * √(discSq a ε x)
        = (√(discSq a ε x) ^ 2) ^ 2 := by ring
      _ = discSq a ε x ^ 2 := by rw [hr]
  rw [div_eq_mul_inv, ← h4, mul_inv_rev]
  ring

private def overPointFin : (Fin 2 → ℝ) × ℝ → (Fin 3 → ℝ) :=
  fun p => ![p.1 0, p.1 1, p.2]

private lemma measurable_overPointFin : Measurable overPointFin := by
  refine measurable_pi_lambda fun i => ?_
  fin_cases i
  · exact (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
  · exact (measurable_pi_apply (1 : Fin 2)).comp measurable_fst
  · exact measurable_snd

private lemma measurePreserving_overPointFin :
    MeasurePreserving overPointFin volume volume := by
  refine ⟨measurable_overPointFin, ?_⟩
  have hrect : ∀ s : Fin 3 → Set ℝ, (∀ i, MeasurableSet (s i)) →
      (Measure.map overPointFin volume) (Set.univ.pi s) =
        ∏ i : Fin 3, (volume : Measure ℝ) (s i) := by
    intro s hs
    rw [Measure.map_apply measurable_overPointFin (MeasurableSet.univ_pi hs)]
    have hpre : overPointFin ⁻¹' Set.univ.pi s =
        (Set.univ.pi (fun j : Fin 2 => s j.castSucc)) ×ˢ (s 2) := by
      ext ⟨u, z⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      constructor
      · intro h
        refine ⟨fun j => ?_, h 2⟩
        fin_cases j
        · exact h 0
        · exact h 1
      · rintro ⟨hu, hz⟩ i
        fin_cases i
        · exact hu 0
        · exact hu 1
        · exact hz
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod]
    have hpi : (volume : Measure (Fin 2 → ℝ)) (Set.univ.pi (fun j : Fin 2 => s j.castSucc)) =
        ∏ j : Fin 2, (volume : Measure ℝ) (s j.castSucc) :=
      Measure.pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) (fun j : Fin 2 => s j.castSucc)
    rw [hpi, Fin.prod_univ_two, Fin.prod_univ_three]
    rfl
  first | exact Measure.pi_eq hrect | exact (Measure.pi_eq hrect).symm

private def overPointME : (E2 × ℝ) ≃ᵐ E3 where
  toFun p := overPoint p.1 p.2
  invFun x := (!₂[x 0, x 1], x 2)
  left_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  measurable_toFun := by
    have h_of2 : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 2)
    have h_to3 : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 3)
    have h1 : MeasurePreserving (Prod.map (@WithLp.ofLp 2 (Fin 2 → ℝ)) (id : ℝ → ℝ)) volume volume := by
      simpa only [Measure.volume_eq_prod] using h_of2.prod (MeasurePreserving.id volume)
    exact h_to3.measurable.comp (measurable_overPointFin.comp h1.measurable)
  measurable_invFun := by
    have h_of3 : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have h_to2 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have h2 : Measurable (fun f : Fin 3 → ℝ => ((![f 0, f 1] : Fin 2 → ℝ), f 2)) := by
      refine Measurable.prodMk ?_ (measurable_pi_apply 2)
      refine measurable_pi_lambda fun i => ?_
      fin_cases i
      · exact measurable_pi_apply 0
      · exact measurable_pi_apply 1
    have h3 : MeasurePreserving (Prod.map (@WithLp.toLp 2 (Fin 2 → ℝ)) (id : ℝ → ℝ)) volume volume := by
      simpa only [Measure.volume_eq_prod] using h_to2.prod (MeasurePreserving.id volume)
    exact h3.measurable.comp (h2.comp h_of3.measurable)

private lemma measurePreserving_overPoint :
    MeasurePreserving overPointME volume volume := by
  have h_of2 : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h_to3 : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have h1 : MeasurePreserving (Prod.map (@WithLp.ofLp 2 (Fin 2 → ℝ)) (id : ℝ → ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod] using h_of2.prod (MeasurePreserving.id volume)
  exact h_to3.comp (measurePreserving_overPointFin.comp h1)

/-- The integral of such a density against the potential. -/
theorem discField_trial {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {q : E2 → ℝ} (hq : Continuous q) (hqs : HasCompactSupport q)
    {η : ℝ → ℝ} (hη : Continuous η) (hηs : HasCompactSupport η) :
    ∫ x : E3, q (discLabel a ε x) * η (x 2) * discField a ε x 2 * discPot a ε x =
      (∫ z, η z / (a + √(z ^ 2 + ε ^ 2))) * ∫ c : E2, q c / (1 + ‖c‖ ^ 2) ^ 2 := by
  let F : E3 → ℝ := fun x => q (discLabel a ε x) * η (x 2) * discField a ε x 2 * discPot a ε x
  change ∫ x : E3, F x = _
  rw [← measurePreserving_overPoint.integral_comp']
  let G : E2 × ℝ → ℝ := fun p =>
    q ((a + √(p.2 ^ 2 + ε ^ 2))⁻¹ • p.1) * η p.2 *
      ((a + √(p.2 ^ 2 + ε ^ 2)) / (‖p.1‖ ^ 2 + (a + √(p.2 ^ 2 + ε ^ 2)) ^ 2) ^ 2)
  have hFG : ∀ p : E2 × ℝ, F (overPointME p) = G p := by
    intro p
    change F (overPoint p.1 p.2) = G p
    simp only [F, G]
    rw [mul_assoc (q _ * η _), discField_two_mul_discPot ha, discLabel_overPoint]
    have hsq : discSq a ε (overPoint p.1 p.2) = ‖p.1‖ ^ 2 + (a + √(p.2 ^ 2 + ε ^ 2)) ^ 2 := by
      rw [discSq, discHeight, overPoint_apply_zero, overPoint_apply_one, overPoint_apply_two,
        norm_sq_E2]
    rw [hsq, discHeight, overPoint_apply_two]
  simp_rw [hFG]
  have ht_pos : ∀ z : ℝ, 0 < a + √(z ^ 2 + ε ^ 2) := fun z => by positivity
  have hG_cont : Continuous G := by
    have ht_cont : Continuous (fun p : E2 × ℝ => a + √(p.2 ^ 2 + ε ^ 2)) :=
      continuous_const.add (((continuous_snd.pow 2).add continuous_const).sqrt)
    have hinv_cont : Continuous (fun p : E2 × ℝ => (a + √(p.2 ^ 2 + ε ^ 2))⁻¹) :=
      ht_cont.inv₀ (fun p => (ht_pos p.2).ne')
    have hsmul_cont : Continuous (fun p : E2 × ℝ => (a + √(p.2 ^ 2 + ε ^ 2))⁻¹ • p.1) :=
      hinv_cont.smul continuous_fst
    have hden_cont : Continuous (fun p : E2 × ℝ => (‖p.1‖ ^ 2 + (a + √(p.2 ^ 2 + ε ^ 2)) ^ 2) ^ 2) :=
      (((continuous_norm.comp continuous_fst).pow 2).add (ht_cont.pow 2)).pow 2
    have hden_ne : ∀ p : E2 × ℝ, (‖p.1‖ ^ 2 + (a + √(p.2 ^ 2 + ε ^ 2)) ^ 2) ^ 2 ≠ 0 := fun p => by
      have := ht_pos p.2; positivity
    exact ((hq.comp hsmul_cont).mul (hη.comp continuous_snd)).mul (ht_cont.div hden_cont hden_ne)
  have hG_supp : HasCompactSupport G := by
    obtain ⟨M, hM⟩ := hηs.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨R, hR⟩ := hqs.isBounded.subset_closedBall (0 : E2)
    let M' : ℝ := max M 0
    let R' : ℝ := max R 0
    let T : ℝ := a + √(M' ^ 2 + ε ^ 2)
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E2) (R' * T)).prod (isCompact_closedBall (0 : ℝ) M')) ?_
    intro p hp
    rw [Function.mem_support] at hp
    have hηz : η p.2 ≠ 0 := by
      intro h0; apply hp; simp [G, h0]
    have hqc : q ((a + √(p.2 ^ 2 + ε ^ 2))⁻¹ • p.1) ≠ 0 := by
      intro h0; apply hp; simp [G, h0]
    have hp2_mem : p.2 ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport η hηz)
    rw [mem_closedBall_zero_iff] at hp2_mem
    have hp2_M' : ‖p.2‖ ≤ M' := hp2_mem.trans (le_max_left M 0)
    have ht_le : a + √(p.2 ^ 2 + ε ^ 2) ≤ T := by
      have hsq : p.2 ^ 2 ≤ M' ^ 2 := by
        have h1 : |p.2| ≤ M' := by simpa [Real.norm_eq_abs] using hp2_M'
        nlinarith [abs_le.mp h1]
      linarith [Real.sqrt_le_sqrt (show p.2 ^ 2 + ε ^ 2 ≤ M' ^ 2 + ε ^ 2 by linarith)]
    have hc_mem : (a + √(p.2 ^ 2 + ε ^ 2))⁻¹ • p.1 ∈ Metric.closedBall (0 : E2) R :=
      hR (subset_tsupport q hqc)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (ht_pos p.2)] at hc_mem
    have hc_R' : (a + √(p.2 ^ 2 + ε ^ 2))⁻¹ * ‖p.1‖ ≤ R' := hc_mem.trans (le_max_left R 0)
    have hp1_le : ‖p.1‖ ≤ R' * T := by
      have ht0 := ht_pos p.2
      have hR'0 : 0 ≤ R' := le_max_right R 0
      have h1 : ‖p.1‖ ≤ R' * (a + √(p.2 ^ 2 + ε ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hc_R' ht0.le
        rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul, mul_comm] at this
        exact this
      exact h1.trans (mul_le_mul_of_nonneg_left ht_le hR'0)
    exact ⟨mem_closedBall_zero_iff.mpr hp1_le, mem_closedBall_zero_iff.mpr hp2_M'⟩
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_supp
  rw [Measure.volume_eq_prod] at hG_int ⊢
  rw [integral_prod_symm G hG_int]
  let h : E2 → ℝ := fun c => q c / (1 + ‖c‖ ^ 2) ^ 2
  have hinner : ∀ z : ℝ,
      ∫ u : E2, G (u, z) = (η z / (a + √(z ^ 2 + ε ^ 2))) * ∫ c : E2, h c := by
    intro z
    set t : ℝ := a + √(z ^ 2 + ε ^ 2) with ht_def
    have ht : 0 < t := ht_pos z
    have hGu : ∀ u : E2, G (u, z) = (η z / t * (t⁻¹) ^ 2) * h (t⁻¹ • u) := by
      intro u
      simp only [G, h, ← ht_def]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
      have hden1 : 1 + (t⁻¹ * ‖u‖) ^ 2 = (‖u‖ ^ 2 + t ^ 2) / t ^ 2 := by
        field_simp [ht.ne'] <;> ring
      rw [hden1]
      have hden2 : ‖u‖ ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [ht.ne', hden2] <;> ring
    simp_rw [hGu]
    rw [integral_const_mul, Measure.integral_comp_smul]
    simp only [finrank_euclideanSpace_fin, abs_pow, abs_inv, abs_of_pos ht, smul_eq_mul]
    field_simp [ht.ne'] <;> ring
  simp_rw [hinner]
  rw [integral_mul_const]

end MagneticThreshold

end
