/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Energy
public import MagneticThreshold.Proofs.Loading

/-! # Theorem 1: the energy inequality -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma static_integrable_sq_norm {F : E3 → E3}
    (hF : MemLp F 2 volume) :
    Integrable (fun x => ‖F x‖ ^ 2) := by
  first
  | exact (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  | simpa only [real_inner_self_eq_norm_sq] using hF.integrable_inner hF

private lemma static_loaded_squares {G : ℝ} {B : E3 → E3}
    (hB₂ : MemLp B 2 volume) {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    {h : E3 → ℝ} (hh : IsLoading G ρ B h) :
    Integrable (fun x => ‖B x‖ ^ 2) ∧
      Integrable (fun x => h x ^ 2 * ‖B x‖ ^ 2) ∧
      (∫ x, h x ^ 2 * ‖B x‖ ^ 2) =
        (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) +
          ∫ x, ‖gravField G ρ x‖ ^ 2 := by
  have hg : MemLp (gravField G ρ) 2 volume :=
    gravField_memLp G hρ.integrable hρ.memLp
  have hhB : MemLp (fun x => h x • B x) 2 volume := by
    exact hh.bounded.smul hB₂
  have hiB := static_integrable_sq_norm hB₂
  have hig := static_integrable_sq_norm hg
  have hihB := static_integrable_sq_norm hhB
  have hiload : Integrable (fun x => h x ^ 2 * ‖B x‖ ^ 2) := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hihB
  have hv : AEStronglyMeasurable (fun x => -gravPotential G ρ x) volume :=
    (grav_integrable G hρ.integrable).2.2.1.aestronglyMeasurable.neg
  have hsourceLp :
      MemLp (fun x => 4 * Real.pi * G * ρ x) (6 / 5) volume :=
    hρ.memLp.const_mul (4 * Real.pi * G)
  obtain ⟨hicross, _, hpair⟩ :=
    (grav_dirichlet G hρ.integrable hρ.memLp).integral_eq
      hv hg.aestronglyMeasurable hhB hsourceLp hh.div_eq
  have hcross :
      (∫ x, ⟪h x • B x, gravField G ρ x⟫) =
        -(∫ x, ‖gravField G ρ x‖ ^ 2) := by
    calc
      _ = -(∫ x, (4 * Real.pi * G * ρ x) * -gravPotential G ρ x) := hpair
      _ = -(4 * Real.pi * G * ∫ x, ρ x * -gravPotential G ρ x) := by
        simp only [mul_assoc, integral_const_mul]
      _ = _ :=
        congrArg (fun t : ℝ => -t)
          (grav_energy_pairing G hρ.integrable hρ.memLp).2.symm
  have hsum :
      (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) =
        (∫ x, ‖gravField G ρ x‖ ^ 2) +
          (∫ x, ‖h x • B x‖ ^ 2) +
            2 * (∫ x, ⟪h x • B x, gravField G ρ x⟫) := by
    calc
      _ = ∫ x, (‖gravField G ρ x‖ ^ 2 + ‖h x • B x‖ ^ 2) +
          2 * ⟪h x • B x, gravField G ρ x⟫ := by
        apply integral_congr_ae
        filter_upwards [] with x
        nlinarith only [
          norm_add_sq_real (gravField G ρ x) (h x • B x),
          real_inner_comm (gravField G ρ x) (h x • B x)]
      _ = (∫ x, ‖gravField G ρ x‖ ^ 2 + ‖h x • B x‖ ^ 2) +
          ∫ x, 2 * ⟪h x • B x, gravField G ρ x⟫ := by
        exact integral_add (hig.add hihB) (hicross.const_mul 2)
      _ = _ := by
        rw [integral_add hig hihB, integral_const_mul]
  refine ⟨hiB, hiload, ?_⟩
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsum
  rw [hcross] at hsum
  linarith

private lemma static_loading_sq_ae {G lam : ℝ} (hG : 0 < G)
    (hlam : 0 ≤ lam) {h : E3 → ℝ}
    (hsup : eLpNorm h ∞ volume = ENNReal.ofReal (√G * lam)) :
    ∀ᵐ x, h x ^ 2 ≤ G * lam ^ 2 := by
  have hH : 0 ≤ √G * lam := mul_nonneg (Real.sqrt_nonneg G) hlam
  have hmeas : AEStronglyMeasurable h volume := by
    by_contra hnot
    have htop : eLpNorm h ∞ volume = ⊤ := by
      simp [eLpNorm, hnot]
    exact ENNReal.ofReal_ne_top (hsup.symm.trans htop)
  have haebound : ∀ᵐ x, ‖h x‖ₑ ≤ eLpNorm h ∞ volume := by
    rw [eLpNorm_exponent_top hmeas]
    exact ae_le_eLpNormEssSup (f := h) (μ := volume)
  rw [hsup] at haebound
  filter_upwards [haebound] with x hx
  have hx' : |h x| ≤ √G * lam := by
    have hreal := ENNReal.toReal_mono
      (ENNReal.ofReal_ne_top : ENNReal.ofReal (√G * lam) ≠ ⊤) hx
    rw [ENNReal.toReal_ofReal hH] at hreal
    simpa [Real.norm_eq_abs] using hreal
  calc
    h x ^ 2 = |h x| ^ 2 := (sq_abs (h x)).symm
    _ ≤ (√G * lam) ^ 2 := by
      simpa only [pow_two] using
        (mul_le_mul hx' hx' (abs_nonneg (h x)) hH)
    _ = G * lam ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hG.le]

theorem prove_static_identity {G lam : ℝ} (hG : 0 < G) (hlam : 0 ≤ lam) {B : E3 → E3} (hB₂ : MemLp B 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ} (hh : IsLoading G ρ B h) (hsup : eLpNorm h ∞ volume = ENNReal.ofReal (√G * lam)) :
    MemLp (gravField G ρ) 2 volume ∧
    8 * Real.pi * G * (lam ^ 2 * magEnergy B - |gravEnergy G ρ|) =
        (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) + ∫ x, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 ∧
      0 ≤ (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) + ∫ x, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 := by
  obtain ⟨hiB, hiload, hload⟩ := static_loaded_squares hB₂ hρ hh
  have hsplit :
      (∫ x, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2) =
        G * lam ^ 2 * (∫ x, ‖B x‖ ^ 2) -
          ∫ x, h x ^ 2 * ‖B x‖ ^ 2 := by
    calc
      _ = ∫ x, G * lam ^ 2 * ‖B x‖ ^ 2 - h x ^ 2 * ‖B x‖ ^ 2 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by ring)
      _ = _ := by
        rw [integral_sub (hiB.const_mul (G * lam ^ 2)) hiload,
          integral_const_mul]
  refine ⟨gravField_memLp G hρ.integrable hρ.memLp, ?_, ?_⟩
  · rw [hsplit, hload, abs_gravEnergy hG ρ, magEnergy]
    field_simp [ne_of_gt hG, ne_of_gt Real.pi_pos] <;> ring
  · apply add_nonneg
    · exact integral_nonneg (fun x => sq_nonneg _)
    · apply integral_nonneg_of_ae
      filter_upwards [static_loading_sq_ae hG hlam hsup] with x hx
      exact mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)

/-- The energy of a cloud is at most the energy of the loaded field. -/
theorem gravEnergy_le_loaded {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB₂ : MemLp B 2 volume) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ B h) : |gravEnergy G ρ| ≤ 1 / (8 * Real.pi * G) * ∫ x, h x ^ 2 * ‖B x‖ ^ 2 := by
  obtain ⟨_, _, hload⟩ := static_loaded_squares hB₂ hρ hh
  rw [abs_gravEnergy hG ρ]
  apply mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hload]
  exact le_add_of_nonneg_left (integral_nonneg (fun x => sq_nonneg _))

private lemma static_weighted_upper (G : ℝ) (ρ : E3 → ℝ)
    (Ψ : ℝ → E3 → E3) {B : E3 → E3}
    (hB : IsRegularField B) (hB₂ : MemLp B 2 volume) :
    ENNReal.ofReal (1 / (8 * Real.pi)) *
        (∫⁻ x, (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2 *
          ENNReal.ofReal (‖B x‖ ^ 2)) ≤
      loadRatio G ρ Ψ ^ 2 * ENNReal.ofReal (magEnergy B) := by
  rcases hB.lipschitz with ⟨K, hK⟩
  have hw : Measurable (fun x => ENNReal.ofReal (‖B x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (hK.continuous.measurable.norm.pow_const 2)
  have hsup :
      ∀ᵐ x ∂volume, massPerFlux ρ Ψ x ≤ essSup (massPerFlux ρ Ψ) volume :=
    ENNReal.ae_le_essSup (massPerFlux ρ Ψ)
  have hlin :
      (∫⁻ x, (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2 *
        ENNReal.ofReal (‖B x‖ ^ 2)) ≤
      loadRatio G ρ Ψ ^ 2 * ∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2) := by
    calc
      _ ≤ ∫⁻ x, loadRatio G ρ Ψ ^ 2 * ENNReal.ofReal (‖B x‖ ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [hsup] with x hx
        dsimp only [loadRatio]
        gcongr <;> assumption
      _ = _ := lintegral_const_mul _ hw
  have hmag :
      ENNReal.ofReal (magEnergy B) =
        ENNReal.ofReal (1 / (8 * Real.pi)) *
          ∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2) := by
    rw [magEnergy, ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact ofReal_integral_eq_lintegral_ofReal
      (static_integrable_sq_norm hB₂)
      (Filter.Eventually.of_forall (fun x => sq_nonneg (‖B x‖)))
  calc
    _ ≤ ENNReal.ofReal (1 / (8 * Real.pi)) *
        (loadRatio G ρ Ψ ^ 2 * ∫⁻ x, ENNReal.ofReal (‖B x‖ ^ 2)) :=
      mul_le_mul le_rfl hlin bot_le bot_le
    _ = _ := by
      rw [hmag]
      ac_rfl

private lemma static_energy_le_weighted_loading {G : ℝ} (hG : 0 < G)
    {B : E3 → E3} (hB₂ : MemLp B 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    {h : E3 → ℝ} (hh : IsLoading G ρ B h)
    (w : E3 → ℝ≥0∞)
    (hw : ∀ᵐ x, ENNReal.ofReal (h x ^ 2) ≤ ENNReal.ofReal G * w x) :
    ENNReal.ofReal |gravEnergy G ρ| ≤
      ENNReal.ofReal (1 / (8 * Real.pi)) *
        ∫⁻ x, w x * ENNReal.ofReal (‖B x‖ ^ 2) := by
  obtain ⟨_, hiload, _⟩ := static_loaded_squares hB₂ hρ hh
  have hconvert :
      ENNReal.ofReal (∫ x, h x ^ 2 * ‖B x‖ ^ 2) =
        ∫⁻ x, ENNReal.ofReal (h x ^ 2) *
          ENNReal.ofReal (‖B x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hiload
      (Filter.Eventually.of_forall
        (fun x => mul_nonneg (sq_nonneg (h x)) (sq_nonneg (‖B x‖))))]
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall
      (fun x => ENNReal.ofReal_mul (sq_nonneg (h x)))
  have hlin :
      (∫⁻ x, ENNReal.ofReal (h x ^ 2) *
        ENNReal.ofReal (‖B x‖ ^ 2)) ≤
      ENNReal.ofReal G *
        ∫⁻ x, w x * ENNReal.ofReal (‖B x‖ ^ 2) := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal G *
          (w x * ENNReal.ofReal (‖B x‖ ^ 2)) := by
        apply lintegral_mono_ae
        filter_upwards [hw] with x hx
        calc
          _ ≤ (ENNReal.ofReal G * w x) *
              ENNReal.ofReal (‖B x‖ ^ 2) :=
            mul_le_mul hx le_rfl bot_le bot_le
          _ = _ := mul_assoc _ _ _
      _ = _ :=
        lintegral_const_mul' (ENNReal.ofReal G)
          (fun x => w x * ENNReal.ofReal (‖B x‖ ^ 2))
          ENNReal.ofReal_ne_top
  have hc :
      ENNReal.ofReal (1 / (8 * Real.pi * G)) * ENNReal.ofReal G =
        ENNReal.ofReal (1 / (8 * Real.pi)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hG, ne_of_gt Real.pi_pos] <;> ring
  calc
    _ ≤ ENNReal.ofReal
        (1 / (8 * Real.pi * G) * ∫ x, h x ^ 2 * ‖B x‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (gravEnergy_le_loaded hG hB₂ hρ hh)
    _ = ENNReal.ofReal (1 / (8 * Real.pi * G)) *
        ∫⁻ x, ENNReal.ofReal (h x ^ 2) *
          ENNReal.ofReal (‖B x‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), hconvert]
    _ ≤ ENNReal.ofReal (1 / (8 * Real.pi * G)) *
        (ENNReal.ofReal G *
          ∫⁻ x, w x * ENNReal.ofReal (‖B x‖ ^ 2)) :=
      mul_le_mul le_rfl hlin bot_le bot_le
    _ = _ := by
      rw [← mul_assoc, hc]

private def static_cutDensity (ρ : E3 → ℝ)
    (Ψ : ℝ → E3 → E3) (n : ℕ) : E3 → ℝ := by
  classical
  exact fun x =>
    if massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞) then ρ x else 0

private lemma static_cutDensity_bounds {ρ : E3 → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (Ψ : ℝ → E3 → E3) (n : ℕ) (x : E3) :
    0 ≤ static_cutDensity ρ Ψ n x ∧
      static_cutDensity ρ Ψ n x ≤ ρ x := by
  classical
  dsimp only [static_cutDensity]
  split_ifs
  · exact ⟨hρ x, le_rfl⟩
  · exact ⟨le_rfl, hρ x⟩

private lemma static_cutDensity_mass {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) (ρ : E3 → ℝ) (n : ℕ) (x : E3) :
    massPerFlux (static_cutDensity ρ Ψ n) Ψ x =
      if massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞)
      then massPerFlux ρ Ψ x else 0 := by
  classical
  by_cases hx : massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞)
  · change
      (∫⁻ s, ENNReal.ofReal (static_cutDensity ρ Ψ n (Ψ s x))) = _
    simp only [static_cutDensity, massPerFlux_flow hB hΨ ρ, if_pos hx] <;> rfl
  · change
      (∫⁻ s, ENNReal.ofReal (static_cutDensity ρ Ψ n (Ψ s x))) = _
    simp only [static_cutDensity, massPerFlux_flow hB hΨ ρ, if_neg hx,
      ENNReal.ofReal_zero, lintegral_zero]

private lemma static_cutDensity_mass_le_nat {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) (ρ : E3 → ℝ) (n : ℕ) (x : E3) :
    massPerFlux (static_cutDensity ρ Ψ n) Ψ x ≤ (n : ℝ≥0∞) := by
  classical
  rw [static_cutDensity_mass hB hΨ ρ n x]
  split_ifs with hx
  · exact hx
  · exact bot_le

private lemma static_cutDensity_mass_le {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) (ρ : E3 → ℝ) (n : ℕ) (x : E3) :
    massPerFlux (static_cutDensity ρ Ψ n) Ψ x ≤ massPerFlux ρ Ψ x := by
  classical
  rw [static_cutDensity_mass hB hΨ ρ n x]
  split_ifs
  · exact le_rfl
  · exact bot_le

private lemma static_cutDensity_essSup_lt_top {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) (ρ : E3 → ℝ) (n : ℕ) :
    essSup (massPerFlux (static_cutDensity ρ Ψ n) Ψ) volume < ⊤ := by
  have hn :
      essSup (massPerFlux (static_cutDensity ρ Ψ n) Ψ) volume ≤
        (n : ℝ≥0∞) :=
    essSup_le_of_ae_le _ (Filter.Eventually.of_forall
      (static_cutDensity_mass_le_nat hB hΨ ρ n))
  exact lt_of_le_of_lt hn (by simp)

private lemma static_loading_weight_bound {G a : ℝ} (hG : 0 < G)
    {m : ℝ≥0∞}
    (ha : ENNReal.ofReal |a| ≤ ENNReal.ofReal (2 * Real.pi * G) * m) :
    ENNReal.ofReal (a ^ 2) ≤
      ENNReal.ofReal G * (m / ENNReal.ofReal (muCrit G)) ^ 2 := by
  have hμc : 0 < muCrit G := by
    unfold muCrit
    positivity
  have hsq : ∀ b : ℝ, 0 ≤ b →
      ENNReal.ofReal (b ^ 2) = ENNReal.ofReal b ^ 2 := by
    intro b hb
    rw [pow_two, ENNReal.ofReal_mul hb, pow_two]
  have hreal :
      (2 * Real.pi * G) ^ 2 = G * (1 / muCrit G) ^ 2 := by
    simp only [muCrit, one_div_one_div, mul_pow, Real.sq_sqrt hG.le]
    ring
  have hc :
      ENNReal.ofReal (2 * Real.pi * G) ^ 2 =
        ENNReal.ofReal G * (ENNReal.ofReal (muCrit G))⁻¹ ^ 2 := by
    calc
      _ = ENNReal.ofReal ((2 * Real.pi * G) ^ 2) :=
        (hsq _ (by positivity)).symm
      _ = ENNReal.ofReal (G * (1 / muCrit G) ^ 2) :=
        congrArg ENNReal.ofReal hreal
      _ = ENNReal.ofReal G * ENNReal.ofReal (1 / muCrit G) ^ 2 := by
        rw [ENNReal.ofReal_mul hG.le, hsq _ (by positivity)]
      _ = _ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hμc]
  calc
    ENNReal.ofReal (a ^ 2) = ENNReal.ofReal |a| ^ 2 := by
      rw [← sq_abs a]
      exact hsq _ (abs_nonneg a)
    _ ≤ (ENNReal.ofReal (2 * Real.pi * G) * m) ^ 2 := by
      simpa only [pow_two] using (mul_le_mul ha ha bot_le bot_le)
    _ = _ := by
      rw [mul_pow, hc, div_eq_mul_inv, mul_pow]
      ac_rfl

private lemma static_flow_quasiMeasurePreserving {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) :
    QuasiMeasurePreserving (fun p : ℝ × E3 => Ψ p.1 p.2)
      ((volume : Measure ℝ).prod (volume : Measure E3)) volume := by
  obtain ⟨Φ, hΦ, huniq, hpres, _, _, hcont⟩ := flow_facts hB
  have heq : Ψ = Φ := huniq Ψ hΨ
  subst Ψ
  have hmeas : Measurable (fun p : ℝ × E3 => Φ p.1 p.2) :=
    hcont.measurable
  refine ⟨hmeas, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  have hnull : ∀ t : ℝ, (volume : Measure E3) ((Φ t) ⁻¹' s) = 0 := by
    intro t
    have ht :=
      congrArg (fun μ : Measure E3 => μ s) (hpres t).map_eq
    rw [Measure.map_apply (hpres t).measurable hs] at ht
    exact ht.trans hs0
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  calc
    _ = ∫⁻ _t : ℝ, (0 : ℝ≥0∞) := by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall hnull
    _ = 0 := by simp

private lemma static_massPerFlux_aemeasurable {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ}
    (hρ : AEStronglyMeasurable ρ volume) :
    AEMeasurable (massPerFlux ρ Ψ) volume := by
  have hjoint :
      AEMeasurable
        (fun p : ℝ × E3 => ENNReal.ofReal (ρ (Ψ p.1 p.2)))
        ((volume : Measure ℝ).prod (volume : Measure E3)) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hρ.aemeasurable).comp_quasiMeasurePreserving
      (static_flow_quasiMeasurePreserving hB hΨ)
  change AEMeasurable
    (fun x => ∫⁻ s, ENNReal.ofReal (ρ (Ψ s x))) volume
  exact hjoint.lintegral_prod_left'

private lemma static_cutDensity_isDensity {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (n : ℕ) :
    IsDensity (static_cutDensity ρ Ψ n) := by
  classical
  have hs :
      NullMeasurableSet {x | massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞)} volume :=
    (static_massPerFlux_aemeasurable hB hΨ
      hρ.integrable.aestronglyMeasurable).nullMeasurableSet_preimage
        measurableSet_Iic
  have hcut :
      static_cutDensity ρ Ψ n =
        ({x | massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞)}.indicator ρ) := by
    funext x
    by_cases hx : massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞)
    · simp [static_cutDensity, Set.indicator, hx]
    · simp [static_cutDensity, Set.indicator, hx]
  have hm : AEStronglyMeasurable (static_cutDensity ρ Ψ n) volume := by
    rw [hcut]
    exact
      (hρ.integrable.aestronglyMeasurable.aemeasurable.indicator₀ hs).aestronglyMeasurable
  have hbound : ∀ᵐ x, ‖static_cutDensity ρ Ψ n x‖ ≤ ρ x :=
    Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (static_cutDensity_bounds hρ.nonneg Ψ n x).1]
      exact (static_cutDensity_bounds hρ.nonneg Ψ n x).2)
  exact
    ⟨fun x => (static_cutDensity_bounds hρ.nonneg Ψ n x).1,
      hρ.integrable.mono' hm hbound, hρ.memLp.mono' hm hbound⟩

private lemma static_cutDensity_mono {ρ : E3 → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (Ψ : ℝ → E3 → E3) :
    Monotone (static_cutDensity ρ Ψ) := by
  classical
  intro n m hnm x
  dsimp only [static_cutDensity]
  by_cases hn : massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞)
  · have hm : massPerFlux ρ Ψ x ≤ (m : ℝ≥0∞) :=
      hn.trans (by exact_mod_cast hnm)
    rw [if_pos hn, if_pos hm]
  · rw [if_neg hn]
    split_ifs
    · exact hρ x
    · exact le_rfl

private lemma static_cutDensity_eventually_eq {ρ : E3 → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (Ψ : ℝ → E3 → E3)
    (hμ : ∀ᵐ x, 0 < ρ x → massPerFlux ρ Ψ x < ⊤) :
    ∀ᵐ x, ∀ᶠ n : ℕ in atTop, static_cutDensity ρ Ψ n x = ρ x := by
  classical
  filter_upwards [hμ] with x hxμ
  by_cases hx : 0 < ρ x
  · obtain ⟨n, hn⟩ := exists_nat_gt (massPerFlux ρ Ψ x).toReal
    have hnμ : massPerFlux ρ Ψ x ≤ (n : ℝ≥0∞) := by
      calc
        _ = ENNReal.ofReal (massPerFlux ρ Ψ x).toReal :=
          (ENNReal.ofReal_toReal (ne_of_lt (hxμ hx))).symm
        _ ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal hn.le
        _ = (n : ℝ≥0∞) := by simp
    refine Filter.eventually_atTop.2 ⟨n, ?_⟩
    intro m hnm
    have hmμ : massPerFlux ρ Ψ x ≤ (m : ℝ≥0∞) :=
      hnμ.trans (by exact_mod_cast hnm)
    simp only [static_cutDensity, if_pos hmμ]
  · have hz : ρ x = 0 := le_antisymm (le_of_not_gt hx) (hρ x)
    exact Filter.Eventually.of_forall (fun n => by
      simp [static_cutDensity, hz])

private lemma static_energy_tendsto_of_eventually_eq {G : ℝ}
    (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (σ : ℕ → E3 → ℝ) (hσ : ∀ n, IsDensity (σ n))
    (hmono : Monotone σ) (hle : ∀ n x, σ n x ≤ ρ x)
    (heq : ∀ᵐ x, ∀ᶠ n : ℕ in atTop, σ n x = ρ x) :
    Tendsto (fun n => ENNReal.ofReal |gravEnergy G (σ n)|)
      atTop (𝓝 (ENNReal.ofReal |gravEnergy G ρ|)) := by
  let f : ℕ → E3 → E3 → ℝ≥0∞ :=
    fun n x y => ENNReal.ofReal (σ n x * σ n y / ‖x - y‖)
  let fρ : E3 → E3 → ℝ≥0∞ :=
    fun x y => ENNReal.ofReal (ρ x * ρ y / ‖x - y‖)
  have hm : ∀ n, AEMeasurable (σ n) volume :=
    fun n => (hσ n).integrable.aestronglyMeasurable.aemeasurable
  have hf :
      ∀ n, AEMeasurable (Function.uncurry (f n))
        ((volume : Measure E3).prod (volume : Measure E3)) := by
    intro n
    have hmul :
        AEMeasurable (fun p : E3 × E3 => σ n p.1 * σ n p.2)
          ((volume : Measure E3).prod (volume : Measure E3)) :=
      (hm n).comp_fst.mul (hm n).comp_snd
    have hden : Measurable (fun p : E3 × E3 => ‖p.1 - p.2‖) :=
      (continuous_fst.sub continuous_snd).norm.measurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (hmul.div hden.aemeasurable)
  have hfy : ∀ n x, AEMeasurable (f n x) volume := by
    intro n x
    have hden : Measurable (fun y : E3 => ‖x - y‖) :=
      (continuous_const.sub continuous_id).norm.measurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (((hm n).const_mul (σ n x)).div hden.aemeasurable)
  have hfm : Monotone f := by
    intro n m hnm x y
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hmono hnm x) (hmono hnm y)
        ((hσ n).nonneg y) ((hσ m).nonneg x))
      (norm_nonneg _)
  have hfbound : ∀ n x y, f n x y ≤ fρ x y := by
    intro n x y
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hle n x) (hle n y)
        ((hσ n).nonneg y) (hρ.nonneg x))
      (norm_nonneg _)
  have hsup_point :
      ∀ᵐ x, ∀ᵐ y, (⨆ n, f n x y) = fρ x y := by
    filter_upwards [heq] with x hx
    filter_upwards [heq] with y hy
    apply le_antisymm
    · exact iSup_le (fun n => hfbound n x y)
    · obtain ⟨n, hnx, hny⟩ := (hx.and hy).exists
      apply le_iSup_of_le n
      exact le_of_eq (by
        dsimp only [f, fρ]
        rw [hnx, hny])
  have hi : ∀ n, AEMeasurable (fun x => ∫⁻ y, f n x y) volume :=
    fun n => (hf n).lintegral_prod_right'
  have hinnerMono : Monotone (fun n x => ∫⁻ y, f n x y) := by
    intro n m hnm x
    exact lintegral_mono (fun y => hfm hnm x y)
  have hsup :
      (⨆ n, ∫⁻ x, ∫⁻ y, f n x y) =
        ∫⁻ x, ∫⁻ y, fρ x y := by
    calc
      _ = ∫⁻ x, ⨆ n, ∫⁻ y, f n x y :=
        (lintegral_iSup' hi (by
          first
          | exact hinnerMono
          | exact Filter.Eventually.of_forall
              (fun x n m hnm => hinnerMono hnm x))).symm
      _ = ∫⁻ x, ∫⁻ y, fρ x y := by
        apply lintegral_congr_ae
        filter_upwards [hsup_point] with x hx
        calc
          _ = ∫⁻ y, ⨆ n, f n x y :=
            (lintegral_iSup' (fun n => hfy n x) (by
              first
              | exact fun n m hnm y => hfm hnm x y
              | exact Filter.Eventually.of_forall
                  (fun y n m hnm => hfm hnm x y))).symm
          _ = _ := lintegral_congr_ae hx
  have hEmono :
      Monotone (fun n => ENNReal.ofReal |gravEnergy G (σ n)|) := by
    intro n m hnm
    exact ENNReal.ofReal_le_ofReal
      (gravEnergy_mono hG (hσ n) (hσ m) (hmono hnm))
  have hEsup :
      (⨆ n, ENNReal.ofReal |gravEnergy G (σ n)|) =
        ENNReal.ofReal |gravEnergy G ρ| := by
    calc
      _ = ⨆ n, ENNReal.ofReal (G / 2) *
          ∫⁻ x, ∫⁻ y, f n x y := by
        apply iSup_congr
        intro n
        exact gravEnergy_double hG (hσ n)
      _ = ENNReal.ofReal (G / 2) *
          (⨆ n, ∫⁻ x, ∫⁻ y, f n x y) := by
        rw [ENNReal.mul_iSup]
      _ = ENNReal.ofReal (G / 2) *
          ∫⁻ x, ∫⁻ y, fρ x y := by
        rw [hsup]
      _ = _ := (gravEnergy_double hG hρ).symm
  rw [← hEsup]
  exact tendsto_atTop_iSup hEmono

private lemma static_cutDensity_facts {G : ℝ} (hG : 0 < G)
    {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hμ : ∀ᵐ x, 0 < ρ x → massPerFlux ρ Ψ x < ⊤) :
    (∀ n, IsDensity (static_cutDensity ρ Ψ n)) ∧
      Tendsto
        (fun n => ENNReal.ofReal |gravEnergy G (static_cutDensity ρ Ψ n)|)
        atTop (𝓝 (ENNReal.ofReal |gravEnergy G ρ|)) := by
  have hσ : ∀ n, IsDensity (static_cutDensity ρ Ψ n) :=
    static_cutDensity_isDensity hB hΨ hρ
  refine ⟨hσ, ?_⟩
  exact static_energy_tendsto_of_eventually_eq hG hρ
    (static_cutDensity ρ Ψ) hσ (static_cutDensity_mono hρ.nonneg Ψ)
    (fun n x => (static_cutDensity_bounds hρ.nonneg Ψ n x).2)
    (static_cutDensity_eventually_eq hρ.nonneg Ψ hμ)

private lemma static_loading_approximation {G : ℝ} (hG : 0 < G)
    {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hμ : ∀ᵐ x, 0 < ρ x → massPerFlux ρ Ψ x < ⊤) :
    ∃ σ : ℕ → E3 → ℝ,
      (∀ n, IsDensity (σ n)) ∧
      (∀ n, ∃ h : E3 → ℝ, IsLoading G (σ n) B h ∧
        ∀ᵐ x, ENNReal.ofReal (h x ^ 2) ≤
          ENNReal.ofReal G *
            (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2) ∧
      Tendsto (fun n => ENNReal.ofReal |gravEnergy G (σ n)|) atTop
        (𝓝 (ENNReal.ofReal |gravEnergy G ρ|)) := by
  obtain ⟨hσ, hlim⟩ := static_cutDensity_facts hG hB hΨ hρ hμ
  refine ⟨static_cutDensity ρ Ψ, hσ, ?_, hlim⟩
  intro n
  have hfin := static_cutDensity_essSup_lt_top hB hΨ ρ n
  obtain ⟨h, hh, _, hpoint, _⟩ :=
    (prove_lemma_loading hG hB hΨ (hσ n).nonneg (hσ n).integrable).2.2 hfin
  refine ⟨h, hh, ?_⟩
  filter_upwards [hpoint] with x hx
  apply static_loading_weight_bound hG
  exact hx.trans
    (mul_le_mul le_rfl (static_cutDensity_mass_le hB hΨ ρ n x) bot_le bot_le)

private lemma static_weighted_lower {G : ℝ} (hG : 0 < G)
    {B : E3 → E3} (hB : IsRegularField B) (hB₂ : MemLp B 2 volume)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hμ : ∀ᵐ x, 0 < ρ x → massPerFlux ρ Ψ x < ⊤) :
    ENNReal.ofReal |gravEnergy G ρ| ≤
      ENNReal.ofReal (1 / (8 * Real.pi)) *
        ∫⁻ x, (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2 *
          ENNReal.ofReal (‖B x‖ ^ 2) := by
  obtain ⟨σ, hσ, hσload, hσlim⟩ :=
    static_loading_approximation hG hB hΨ hρ hμ
  apply le_of_tendsto hσlim
  exact Filter.Eventually.of_forall (fun n => by
    obtain ⟨h, hh, hbound⟩ := hσload n
    exact static_energy_le_weighted_loading hG hB₂ (hσ n) hh
      (fun x => (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2)
      hbound)

theorem prove_static_weighted {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B) (hB₂ : MemLp B 2 volume)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hμ : ∀ᵐ x, 0 < ρ x → massPerFlux ρ Ψ x < ⊤) :
    ENNReal.ofReal |gravEnergy G ρ| ≤
        ENNReal.ofReal (1 / (8 * Real.pi)) *
          ∫⁻ x, (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2 * ENNReal.ofReal (‖B x‖ ^ 2) ∧
      ENNReal.ofReal (1 / (8 * Real.pi)) *
          ∫⁻ x, (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2 * ENNReal.ofReal (‖B x‖ ^ 2) ≤
        loadRatio G ρ Ψ ^ 2 * ENNReal.ofReal (magEnergy B) := by
  exact ⟨static_weighted_lower hG hB hB₂ hΨ hρ hμ,
    static_weighted_upper G ρ Ψ hB hB₂⟩

end MagneticThreshold

end
