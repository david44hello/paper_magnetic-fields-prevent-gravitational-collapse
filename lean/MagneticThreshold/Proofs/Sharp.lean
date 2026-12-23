/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DiscField
public import MagneticThreshold.Proofs.DiscLoad
public import MagneticThreshold.Proofs.Energy
public import MagneticThreshold.Proofs.Flow

/-! # Theorem 5: the constant cannot be improved -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem lintegral_comp_div {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) : ∫⁻ s, ENNReal.ofReal c⁻¹ * g (s / c) = ∫⁻ s, g s := by
  have h1 := Real.smul_map_volume_mul_left (inv_ne_zero hc.ne')
  have h2 : ∫⁻ s, g s = ENNReal.ofReal |c⁻¹| * ∫⁻ s, g (c⁻¹ * s) := by
    conv_lhs => rw [← h1]
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_map_equiv g (Homeomorph.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')).toMeasurableEquiv
  rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_pos (by positivity)]
  simp only [div_eq_inv_mul]

theorem gravField_contracted (G : ℝ) (ρ : E3 → ℝ) {a : ℝ} (ha : 0 < a) (x : E3) :
    gravField G (fun y => (a ^ 3)⁻¹ * ρ (a⁻¹ • y)) x = (a ^ 2)⁻¹ • gravField G ρ (a⁻¹ • x) := by
  let F : E3 → E3 := fun z => (ρ z / ‖a⁻¹ • x - z‖ ^ 3) • (a⁻¹ • x - z)
  have h1 : ∀ y, ((a ^ 3)⁻¹ * ρ (a⁻¹ • y) / ‖x - y‖ ^ 3) • (x - y) = (a ^ 5)⁻¹ • F (a⁻¹ • y) := by
    intro y
    have h2 : x - y = a • (a⁻¹ • x - a⁻¹ • y) := by rw [← smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    simp only [F]
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, smul_smul]
    congr 1
    by_cases h0 : ‖a⁻¹ • x - a⁻¹ • y‖ = 0
    · simp [h0]
    · field_simp
  unfold gravField
  simp_rw [h1]
  rw [integral_smul, Measure.integral_comp_inv_smul (volume : Measure E3) F a]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [abs_of_pos (by positivity), smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Energies, flow and load of the contracted states. -/
theorem contracted_state {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} {B : E3 → E3} {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {a : ℝ} (ha : 0 < a) :
    IsFlow (fun x => (a ^ 2)⁻¹ • B (a⁻¹ • x)) (fun s x => a • Ψ (s / a ^ 3) (a⁻¹ • x)) ∧
    (∀ x, massPerFlux (fun y => (a ^ 3)⁻¹ * ρ (a⁻¹ • y)) (fun s x => a • Ψ (s / a ^ 3) (a⁻¹ • x)) (a • x) = massPerFlux ρ Ψ x) ∧
    magEnergy (fun x => (a ^ 2)⁻¹ • B (a⁻¹ • x)) = magEnergy B / a ∧
    gravEnergy G (fun y => (a ^ 3)⁻¹ * ρ (a⁻¹ • y)) = gravEnergy G ρ / a := by
  have hinv : ∀ x : E3, a⁻¹ • (a • x) = x := fun x => by rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hinv' : ∀ x : E3, a • (a⁻¹ • x) = x := fun x => by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hsq : ∀ F : E3 → E3, ∫ x, ‖(a ^ 2)⁻¹ • F (a⁻¹ • x)‖ ^ 2 = (∫ x, ‖F x‖ ^ 2) / a := by
    intro F
    have h1 : ∀ x, ‖(a ^ 2)⁻¹ • F (a⁻¹ • x)‖ ^ 2 = ((a ^ 2)⁻¹) ^ 2 * (fun z => ‖F z‖ ^ 2) (a⁻¹ • x) := fun x => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp_rw [h1]
    rw [integral_const_mul, Measure.integral_comp_inv_smul (volume : Measure E3) (fun z => ‖F z‖ ^ 2) a]
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field_simp
  refine ⟨⟨fun x => ?_, fun s x => ?_⟩, fun x => ?_, ?_, ?_⟩
  · rw [zero_div, hΨ.zero, hinv']
  · have h1 := ((hΨ.deriv (s / a ^ 3) (a⁻¹ • x)).scomp s ((hasDerivAt_id s).div_const (a ^ 3))).const_smul a
    have h2 : HasDerivAt (fun s => a • Ψ (s / a ^ 3) (a⁻¹ • x)) (a • ((1 / a ^ 3) • B (Ψ (s / a ^ 3) (a⁻¹ • x)))) s := h1
    convert h2 using 1
    rw [hinv, smul_smul]
    congr 1
    field_simp
  · unfold massPerFlux
    simp only [hinv]
    rw [← lintegral_comp_div (by positivity : 0 < a ^ 3) fun s => ENNReal.ofReal (ρ (Ψ s x))]
    refine lintegral_congr fun s => ?_
    rw [ENNReal.ofReal_mul (by positivity)]
  · unfold magEnergy
    rw [hsq]
    ring
  · unfold gravEnergy
    simp_rw [gravField_contracted G ρ ha]
    rw [hsq]
    ring

theorem integral_ball_plane {K : ℝ} (hK : 0 < K) : ∫ c in Metric.ball (0 : E2) K, 1 / (1 + ‖c‖ ^ 2) ^ 2 = Real.pi * (1 - 1 / (1 + K ^ 2)) := by
  let f : ℝ → ℝ := (Iio K).indicator fun s => 1 / (1 + s ^ 2) ^ 2
  have h1 : ∫ c in Metric.ball (0 : E2) K, 1 / (1 + ‖c‖ ^ 2) ^ 2 = ∫ c : E2, f ‖c‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : ‖x‖ < K <;> simp [f, hx]
  have h2 : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [Real.pi_pos.le]
  have h3 : ∫ s in Ioi (0 : ℝ), s ^ (2 - 1) • f s = ∫ s in (0 : ℝ)..K, s / (1 + s ^ 2) ^ 2 := by
    rw [intervalIntegral.integral_of_le hK.le, ← integral_Ioc_eq_integral_Ioo.symm, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : 0 < s <;> by_cases hs' : s < K <;> simp [f, hs, hs', div_eq_mul_inv]
  have h4 : ∫ s in (0 : ℝ)..K, s / (1 + s ^ 2) ^ 2 = -(1 / 2) * (1 + K ^ 2)⁻¹ - -(1 / 2) * (1 + 0 ^ 2)⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => -(1 / 2) * (1 + s ^ 2)⁻¹) (fun s _ => ?_) ?_
    · have h5 : 0 < 1 + s ^ 2 := by positivity
      have h6 : HasDerivAt (fun s : ℝ => -(1 / 2) * (1 + s ^ 2)⁻¹) (-(1 / 2) * (-(2 * s) / (1 + s ^ 2) ^ 2)) s := by
        have h7 := ((((hasDerivAt_pow 2 s).const_add 1)).inv h5.ne').const_mul (-(1 / 2))
        simpa using h7
      convert h6 using 1
      field_simp
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_id.div (by fun_prop) fun s => by positivity
  rw [h1, integral_fun_norm_addHaar, h2]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [h3, h4]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem norm_gradient_eq (f : E3 → ℝ) (x : E3) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

theorem contDiff_discLabel {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ContDiff ℝ ∞ (discLabel a ε) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : E3 => y i := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (h 0).div (contDiff_discHeight hε) fun x => (discHeight_pos ha x).1.ne'
  · exact (h 1).div (contDiff_discHeight hε) fun x => (discHeight_pos ha x).1.ne'

/-- The choice of the two small numbers. -/
theorem sharp_numbers {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) : ∃ e K : ℝ, 0 < e ∧ e ≤ 1 ∧ 0 < K ∧
    2 * lam ^ 2 * (1 - 1 / (1 + 2 * e) * (1 - 1 / (1 + K ^ 2))) ≤ ε := by
  let e : ℝ := min 1 (ε / (8 * lam ^ 2))
  let K : ℝ := √(4 * lam ^ 2 / ε)
  have he : 0 < e := lt_min one_pos (by positivity)
  have he' : e * (8 * lam ^ 2) ≤ ε := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hK2 : K ^ 2 = 4 * lam ^ 2 / ε := Real.sq_sqrt (by positivity)
  refine ⟨e, K, he, min_le_left _ _, Real.sqrt_pos.2 (by positivity), ?_⟩
  have h1 : 1 - 2 * e ≤ 1 / (1 + 2 * e) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : 1 / (1 + K ^ 2) ≤ ε / (4 * lam ^ 2) := by
    rw [hK2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ε * (1 + 4 * lam ^ 2 / ε) = ε + 4 * lam ^ 2 := by field_simp
    rw [this]
    linarith
  have h3 : 0 ≤ 1 / (1 + K ^ 2) := by positivity
  have h4 : 1 / (1 + 2 * e) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have h5 : 1 - 1 / (1 + 2 * e) * (1 - 1 / (1 + K ^ 2)) ≤ 2 * e + ε / (4 * lam ^ 2) := by nlinarith [mul_le_mul_of_nonneg_right h4 h3]
  calc 2 * lam ^ 2 * (1 - 1 / (1 + 2 * e) * (1 - 1 / (1 + K ^ 2))) ≤ 2 * lam ^ 2 * (2 * e + ε / (4 * lam ^ 2)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = e * (8 * lam ^ 2) / 2 + ε / 2 := by
        field_simp
        ring
    _ ≤ ε := by linarith

/-- The factor `λ²` of Theorems 1 and 2 cannot be improved for any `λ > 0`: there are smooth clouds with compact support in smooth, bounded, Lipschitz, square integrable
fields without divergence, with the largest mass per flux `λ μ_c`, for which `|W| / E_mag` is as close to `λ²` as we like. -/
theorem prove_sharp_ratio {G lam ε : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ (ρ : E3 → ℝ) (B : E3 → E3) (Ψ : ℝ → E3 → E3), ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ContDiff ℝ ∞ B ∧ IsRegularField B ∧ MemLp B 2 volume ∧ IsFlow B Ψ ∧ loadRatio G ρ Ψ = ENNReal.ofReal lam ∧
      0 < magEnergy B ∧ (lam ^ 2 - ε) * magEnergy B ≤ |gravEnergy G ρ| := by
  obtain ⟨e, K, he, he1, hK, hnum⟩ := sharp_numbers hlam hε
  have hpi := Real.pi_pos
  have hsG : 0 < √G := Real.sqrt_pos.2 hG
  have hmu : 0 < muCrit G := by
    unfold muCrit
    positivity
  have h1' : (0 : ℝ) < 1 := one_pos
  let B : E3 → E3 := discField 1 e
  have hBreg : IsRegularField B := discField_regular h1' he
  obtain ⟨Ψ, hΨ, -⟩ := flow_facts hBreg
  let χ : ContDiffBump (0 : E2) := ⟨K, 2 * K, hK, by linarith⟩
  let η₀ : ContDiffBump (0 : ℝ) := ⟨e / 2, e, by linarith, by linarith⟩
  let η : ℝ → ℝ := η₀.normed volume
  have hηc : ContDiff ℝ ∞ η := η₀.contDiff_normed
  have hη₀ : ∀ z, 0 ≤ η z := fun z => η₀.nonneg_normed z
  have hηs : HasCompactSupport η := η₀.hasCompactSupport_normed
  have hη1 : ∫ z, η z = 1 := η₀.integral_normed
  have hηout : ∀ z, e < |z| → η z = 0 := by
    intro z hz
    by_contra hne
    have h2 : z ∈ Function.support (η₀.normed volume) := hne
    rw [η₀.support_normed_eq] at h2
    have h3 : |z| < e := by simpa [η₀] using h2
    linarith
  let q : E2 → ℝ := fun c => lam * muCrit G * χ c
  have hq₀ : ∀ c, 0 ≤ q c := fun c => mul_nonneg (by positivity) χ.nonneg
  have hqc : ContDiff ℝ ∞ q := contDiff_const.mul χ.contDiff
  have hqs : HasCompactSupport q := χ.hasCompactSupport.mul_left
  let ρ : E3 → ℝ := fun y => q (discLabel 1 e y) * η (y 2) * discField 1 e y 2
  have hBs : ContDiff ℝ ∞ B := (discField_smooth h1' he).1
  have hB2 : ContDiff ℝ ∞ fun y => discField 1 e y 2 := (contDiff_euclidean.1 hBs) 2
  have hB2pos : ∀ y, 0 < discField 1 e y 2 := fun y => by
    rw [(discField_apply 1 e y).2.2]
    have h2 := (discHeight_pos (ε := e) h1' y).1
    have h3 : 0 < √(discSq 1 e y) := h1'.trans_le (discSq_facts h1' y).2.2.2.1
    positivity
  have hρc : ContDiff ℝ ∞ ρ :=
    ((hqc.comp (contDiff_discLabel h1' he)).mul (hηc.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)).mul hB2
  have hρ₀ : ∀ x, 0 ≤ ρ x := fun x => mul_nonneg (mul_nonneg (hq₀ _) (hη₀ _)) (hB2pos x).le
  have hρs : HasCompactSupport ρ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (6 * K + 1)) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    by_contra hne
    have hz : |x 2| ≤ e := by
      by_contra hcon
      push Not at hcon
      exact hne (by simp only [ρ]; rw [hηout _ hcon]; ring)
    have hc : ‖discLabel 1 e x‖ < 2 * K := by
      by_contra hcon
      push Not at hcon
      refine hne ?_
      have h2 : χ (discLabel 1 e x) = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hcon)
      simp only [ρ, q]
      rw [h2]
      ring
    have ht : discHeight 1 e x ≤ 3 := by
      have h2 : √(x 2 ^ 2 + e ^ 2) ≤ 2 := by
        refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
        have h3 : x 2 ^ 2 ≤ e ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hz 2
        nlinarith
      unfold discHeight
      linarith
    have ht0 := (discHeight_pos (ε := e) h1' x).1
    have h2 : ‖x‖ ^ 2 ≤ (6 * K + 1) ^ 2 := by
      have h3 : x 0 ^ 2 + x 1 ^ 2 = discHeight 1 e x ^ 2 * ‖discLabel 1 e x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp only [discLabel]
        simp
        field_simp
      have h4 : discHeight 1 e x ^ 2 * ‖discLabel 1 e x‖ ^ 2 ≤ 3 ^ 2 * (2 * K) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ ht0.le ht 2) (pow_le_pow_left₀ (norm_nonneg _) hc.le 2) (by positivity) (by positivity)
      have h5 : x 2 ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (hz.trans he1) 2
        simpa using this
      rw [normSq_E3, h3]
      nlinarith
    exact absurd ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2) (not_le.2 hx)
  have hρd : IsDensity ρ := ⟨hρ₀, hρc.continuous.integrable_of_hasCompactSupport hρs, hρc.continuous.memLp_of_hasCompactSupport hρs⟩
  -- the load
  have hload : ∀ x, massPerFlux ρ Ψ x = ENNReal.ofReal (q (discLabel 1 e x)) := by
    intro x
    have h2 := discField_load h1' he hΨ hq₀ hηc.continuous hη₀ hηs x
    rw [hη1, mul_one] at h2
    exact h2
  have hess : essSup (massPerFlux ρ Ψ) volume = ENNReal.ofReal (lam * muCrit G) := by
    refine le_antisymm (essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)) ?_
    · rw [hload]
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_of_le_one_right (by positivity) χ.le_one
    · let U : Set E3 := {x | ‖discLabel 1 e x‖ < K}
      have hUo : IsOpen U := isOpen_lt (contDiff_discLabel h1' he).continuous.norm continuous_const
      have hUn : U.Nonempty := ⟨0, by
        have h2 : discLabel 1 e 0 = 0 := by
          ext i
          fin_cases i <;> simp [discLabel]
        simp only [U, mem_setOf_eq, h2, norm_zero]
        exact hK⟩
      have hae : ∀ᵐ x, massPerFlux ρ Ψ x ≤ essSup (massPerFlux ρ Ψ) volume := ae_le_essSup
      obtain ⟨x, hxU, hx⟩ : ∃ x ∈ U, massPerFlux ρ Ψ x ≤ essSup (massPerFlux ρ Ψ) volume := by
        by_contra hcon
        push Not at hcon
        refine hUo.measure_ne_zero volume hUn (measure_mono_null (fun x hx => ?_) hae)
        exact not_le.2 (hcon x hx)
      rw [hload] at hx
      have h2 : q (discLabel 1 e x) = lam * muCrit G := by
        simp only [q]
        rw [χ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact le_of_lt hxU), mul_one]
      rwa [h2] at hx
  have hratio : loadRatio G ρ Ψ = ENNReal.ofReal lam := by
    rw [loadRatio, hess, ← ENNReal.ofReal_div_of_pos hmu, mul_div_cancel_right₀ _ hmu.ne']
  -- the energies
  obtain ⟨hB₂, hBe, hPe⟩ := discField_energy (a := 1) h1' he
  have hmag : magEnergy B ≤ 1 / 4 := by
    unfold magEnergy
    calc 1 / (8 * Real.pi) * ∫ x, ‖B x‖ ^ 2 ≤ 1 / (8 * Real.pi) * (2 * Real.pi / 1) := mul_le_mul_of_nonneg_left hBe (by positivity)
      _ = 1 / 4 := by
          field_simp
          norm_num
  have hmag₀ : 0 < magEnergy B := by
    unfold magEnergy
    refine mul_pos (by positivity) ?_
    have hint : Integrable fun x => ‖B x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hBs.continuous.aestronglyMeasurable).1 hB₂
    rw [integral_pos_iff_support_of_nonneg (fun x => by positivity) hint]
    have h2 : Function.support (fun x => ‖B x‖ ^ 2) = univ := by
      refine eq_univ_of_forall fun x => ?_
      rw [Function.mem_support]
      have h3 : B x ≠ 0 := fun h0 => by
        have h4 := hB2pos x
        rw [show discField 1 e x = 0 from h0] at h4
        simp at h4
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 h3)
    rw [h2]
    exact isOpen_univ.measure_pos volume univ_nonempty
  let κ : ℝ := lam * √G
  have hκ : 0 < κ := by positivity
  let v : E3 → ℝ := fun x => κ * discPot 1 e x
  have hpot : ContDiff ℝ ∞ (discPot 1 e) := (discField_smooth h1' he).2
  have hvc : ContDiff ℝ ∞ v := contDiff_const.mul hpot
  have hfv : ∀ x, fderiv ℝ v x = κ • fderiv ℝ (discPot 1 e) x := fun x => fderiv_const_mul (hpot.differentiable (by simp) x) κ
  have hdir : HasDirichletGrad v (gradient v) := by
    obtain ⟨C, hC⟩ := discPot_decay h1' he
    refine hasDirichletGrad_of_decay (hvc.of_le (by simp)) (C := κ * C) fun x => ⟨?_, ?_⟩
    · simp only [v]
      rw [abs_mul, abs_of_pos hκ, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC x).1 hκ.le
    · rw [hfv, norm_smul, Real.norm_eq_abs, abs_of_pos hκ, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC x).2 hκ.le
  have hgradc : Continuous (gradient v) := (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hvc.continuous_fderiv (by simp))
  have htrial := gravEnergy_trial hG hρd.integrable hρd.memLp hdir hvc.continuous.aestronglyMeasurable hgradc.aestronglyMeasurable
  have hV : ∫ x, ‖gradient v x‖ ^ 2 ≤ κ ^ 2 * (2 * Real.pi) := by
    have h2 : ∀ x, ‖gradient v x‖ ^ 2 = κ ^ 2 * ‖fderiv ℝ (discPot 1 e) x‖ ^ 2 := fun x => by
      rw [norm_gradient_eq, hfv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [h2]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using hPe
  have hρv : ∫ x, ρ x * v x = κ * ((∫ z, η z / (1 + √(z ^ 2 + e ^ 2))) * ∫ c : E2, q c / (1 + ‖c‖ ^ 2) ^ 2) := by
    rw [← discField_trial h1' he hqc.continuous hqs hηc.continuous hηs, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ρ, v]
    ring
  have hA : 1 / (1 + 2 * e) ≤ ∫ z, η z / (1 + √(z ^ 2 + e ^ 2)) := by
    have h2 : 1 / (1 + 2 * e) = ∫ z, η z * (1 / (1 + 2 * e)) := by rw [integral_mul_const, hη1, one_mul]
    rw [h2]
    have hc2 : Continuous fun z : ℝ => η z / (1 + √(z ^ 2 + e ^ 2)) := hηc.continuous.div (by fun_prop) fun z => by positivity
    have hs2 : HasCompactSupport fun z : ℝ => η z / (1 + √(z ^ 2 + e ^ 2)) := by
      simp only [div_eq_mul_inv]
      exact hηs.mul_right
    refine integral_mono ((hηc.continuous.integrable_of_hasCompactSupport hηs).mul_const _) (hc2.integrable_of_hasCompactSupport hs2) fun z => ?_
    simp only
    rcases lt_or_ge e |z| with hz | hz
    · rw [hηout z hz]
      simp
    · rw [mul_one_div]
      refine div_le_div_of_nonneg_left (hη₀ z) (by positivity) ?_
      have h3 : √(z ^ 2 + e ^ 2) ≤ 2 * e := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h4 : z ^ 2 ≤ e ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hz 2
        nlinarith
      linarith
  have hBq : lam * muCrit G * (Real.pi * (1 - 1 / (1 + K ^ 2))) ≤ ∫ c : E2, q c / (1 + ‖c‖ ^ 2) ^ 2 := by
    rw [← integral_ball_plane hK, ← integral_const_mul, ← integral_indicator measurableSet_ball]
    have hc2 : Continuous fun c : E2 => q c / (1 + ‖c‖ ^ 2) ^ 2 := hqc.continuous.div (by fun_prop) fun c => by positivity
    have hs2 : HasCompactSupport fun c : E2 => q c / (1 + ‖c‖ ^ 2) ^ 2 := by
      simp only [div_eq_mul_inv]
      exact hqs.mul_right
    refine integral_mono_of_nonneg (ae_of_all _ fun c => ?_) (hc2.integrable_of_hasCompactSupport hs2) (ae_of_all _ fun c => ?_)
    · exact indicator_nonneg (fun c _ => by positivity) c
    · by_cases hc : c ∈ Metric.ball (0 : E2) K
      · rw [indicator_of_mem hc]
        simp only [q]
        rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hc), mul_one, mul_one_div]
      · rw [indicator_of_notMem hc]
        exact div_nonneg (hq₀ c) (by positivity)
  refine ⟨ρ, B, Ψ, hρc, hρs, hρ₀, hBs, hBreg, hB₂, hΨ, hratio, hmag₀, ?_⟩
  have hBK : 0 ≤ 1 - 1 / (1 + K ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg K]
  have hmain : lam ^ 2 / 2 * (1 / (1 + 2 * e) * (1 - 1 / (1 + K ^ 2))) ≤ ∫ x, ρ x * v x := by
    rw [hρv]
    have h2 : 1 / (1 + 2 * e) * (lam * muCrit G * (Real.pi * (1 - 1 / (1 + K ^ 2)))) ≤ (∫ z, η z / (1 + √(z ^ 2 + e ^ 2))) * ∫ c : E2, q c / (1 + ‖c‖ ^ 2) ^ 2 :=
      mul_le_mul hA hBq (by positivity) ((by positivity : (0 : ℝ) ≤ 1 / (1 + 2 * e)).trans hA)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 hκ.le)
    simp only [κ, muCrit]
    field_simp
  have hsub : 1 / (8 * Real.pi * G) * ∫ x, ‖gradient v x‖ ^ 2 ≤ lam ^ 2 / 4 := by
    refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans (le_of_eq ?_)
    simp only [κ]
    rw [mul_pow, Real.sq_sqrt hG.le]
    field_simp
    norm_num
  have hW : lam ^ 2 / 4 - ε / 4 ≤ |gravEnergy G ρ| := by
    generalize 1 / (1 + 2 * e) * (1 - 1 / (1 + K ^ 2)) = P at hmain hnum
    have h2 : lam ^ 2 - lam ^ 2 * P ≤ ε / 2 := by linarith
    have h3 : lam ^ 2 / 2 * P = lam ^ 2 * P / 2 := by ring
    rw [h3] at hmain
    linarith
  rcases le_total (lam ^ 2 - ε) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hmag₀.le).trans (abs_nonneg _)
  · calc (lam ^ 2 - ε) * magEnergy B ≤ (lam ^ 2 - ε) * (1 / 4) := mul_le_mul_of_nonneg_left hmag h
      _ ≤ |gravEnergy G ρ| := by linarith

theorem prove_theorem_sharp {G lam : ℝ} (hG : 0 < G) (hlam : 1 < lam) :
    ∃ (ρ : E3 → ℝ) (B : E3 → E3) (Ψ : ℝ → E3 → E3), ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ContDiff ℝ ∞ B ∧ IsRegularField B ∧ MemLp B 2 volume ∧ IsFlow B Ψ ∧ loadRatio G ρ Ψ = ENNReal.ofReal lam ∧
      magEnergy B + gravEnergy G ρ < 0 ∧
      (∀ a : ℝ, 0 < a → ∃ Ψ' : ℝ → E3 → E3, IsFlow (fun x => (a ^ 2)⁻¹ • B (a⁻¹ • x)) Ψ' ∧
        ∀ x, massPerFlux (fun y => (a ^ 3)⁻¹ * ρ (a⁻¹ • y)) Ψ' (a • x) = massPerFlux ρ Ψ x) ∧
      Tendsto (fun a : ℝ => magEnergy (fun x => (a ^ 2)⁻¹ • B (a⁻¹ • x)) + gravEnergy G fun y => (a ^ 3)⁻¹ * ρ (a⁻¹ • y))
        (𝓝[>] 0) atBot := by
  have hε : 0 < (lam ^ 2 - 1) / 2 := by nlinarith
  obtain ⟨ρ, B, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := prove_sharp_ratio hG (zero_lt_one.trans hlam) hε
  have hneg : gravEnergy G ρ = -|gravEnergy G ρ| := by
    rw [abs_gravEnergy hG]
    unfold gravEnergy
    ring
  have hE : magEnergy B + gravEnergy G ρ < 0 := by
    rw [hneg]
    nlinarith
  refine ⟨ρ, B, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, hE, fun a ha => ?_, ?_⟩
  · obtain ⟨c1, c2, -, -⟩ := contracted_state (ρ := ρ) hG h7 ha
    exact ⟨_, c1, c2⟩
  · have hlim : Tendsto (fun a : ℝ => (magEnergy B + gravEnergy G ρ) * a⁻¹) (𝓝[>] 0) atBot := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hE
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨-, -, c3, c4⟩ := contracted_state (ρ := ρ) hG h7 (mem_Ioi.1 ha)
    rw [c3, c4]
    ring

end MagneticThreshold

end
