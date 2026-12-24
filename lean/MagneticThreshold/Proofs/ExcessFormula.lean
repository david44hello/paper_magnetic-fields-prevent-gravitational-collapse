/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Loading

/-! # The excess mass in a regular field -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma excessFormula_keptShare_bounds (G lam₁ : ℝ) (ρ : E3 → ℝ)
    (Ψ : ℝ → E3 → E3) (x : E3) :
    0 ≤ keptShare G lam₁ ρ Ψ x ∧ keptShare G lam₁ ρ Ψ x ≤ 1 := by
  unfold keptShare
  constructor
  · exact ENNReal.toReal_nonneg
  · calc
      (min (1 : ℝ≥0∞)
          (ENNReal.ofReal (lam₁ * muCrit G) / massPerFlux ρ Ψ x)).toReal
          ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by simp) (min_le_left _ _)
      _ = 1 := by simp

private lemma excessFormula_keptShare_flow {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    (G lam₁ : ℝ) (ρ : E3 → ℝ) (t : ℝ) (x : E3) :
    keptShare G lam₁ ρ Ψ (Ψ t x) = keptShare G lam₁ ρ Ψ x := by
  unfold keptShare
  rw [massPerFlux_flow hB hΨ ρ t x]

private lemma excessFormula_kept_density_bounds (G lam₁ : ℝ)
    (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (hρ₀ : ∀ x, 0 ≤ ρ x) :
    ∀ x, 0 ≤ keptShare G lam₁ ρ Ψ x * ρ x ∧
      keptShare G lam₁ ρ Ψ x * ρ x ≤ ρ x := by
  intro x
  have hs := excessFormula_keptShare_bounds G lam₁ ρ Ψ x
  constructor
  · exact mul_nonneg hs.1 (hρ₀ x)
  · calc
      keptShare G lam₁ ρ Ψ x * ρ x ≤ 1 * ρ x :=
        mul_le_mul_of_nonneg_right hs.2 (hρ₀ x)
      _ = ρ x := one_mul _

private lemma excessFormula_integrable_of_part_bounds {ρ ρ₁ : E3 → ℝ}
    (hρ : Integrable ρ) (hm : AEStronglyMeasurable ρ₁ volume)
    (hb : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ ρ x) :
    Integrable ρ₁ := by
  apply hρ.mono' hm
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
  exact (hb x).2

private lemma excessFormula_loading_cap_identity {G : ℝ}
    (hG : 0 < G) (lam₁ : ℝ) :
    (2 * Real.pi * G) * (lam₁ * muCrit G) = √G * lam₁ := by
  have hs : √G ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hG)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hp : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have hdiv : G / √G = √G := by
    apply (div_eq_iff hs).2
    exact (Real.mul_self_sqrt hG.le).symm
  unfold muCrit
  calc
    (2 * Real.pi * G) * (lam₁ * (1 / (2 * Real.pi * √G))) =
        ((2 * Real.pi) / (2 * Real.pi)) * (G / √G) * lam₁ := by
      field_simp [hs, hpi] <;> ring
    _ = √G * lam₁ := by
      rw [div_self hp, one_mul, hdiv]

private lemma excessFormula_truncation_mass_bound (a μ : ℝ≥0∞) :
    ENNReal.ofReal (min (1 : ℝ≥0∞) (a / μ)).toReal * μ ≤ a := by
  have hmin : min (1 : ℝ≥0∞) (a / μ) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (by simp))
  rw [ENNReal.ofReal_toReal hmin]
  by_cases hzero : μ = 0
  · simp [hzero]
  by_cases htop : μ = ⊤
  · simp [htop]
  calc
    min (1 : ℝ≥0∞) (a / μ) * μ ≤ (a / μ) * μ := by
      gcongr <;> exact min_le_right _ _
    _ = a := ENNReal.div_mul_cancel hzero htop

private lemma excessFormula_kept_massPerFlux {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    (G lam₁ : ℝ) (ρ : E3 → ℝ) (x : E3) :
    massPerFlux (fun y => keptShare G lam₁ ρ Ψ y * ρ y) Ψ x =
      ENNReal.ofReal (keptShare G lam₁ ρ Ψ x) * massPerFlux ρ Ψ x := by
  change
    (∫⁻ s : ℝ, ENNReal.ofReal
      (keptShare G lam₁ ρ Ψ (Ψ s x) * ρ (Ψ s x))) =
      ENNReal.ofReal (keptShare G lam₁ ρ Ψ x) *
        (∫⁻ s : ℝ, ENNReal.ofReal (ρ (Ψ s x)))
  calc
    (∫⁻ s : ℝ, ENNReal.ofReal
        (keptShare G lam₁ ρ Ψ (Ψ s x) * ρ (Ψ s x))) =
        ∫⁻ s : ℝ, ENNReal.ofReal (keptShare G lam₁ ρ Ψ x) *
          ENNReal.ofReal (ρ (Ψ s x)) := by
      apply lintegral_congr
      intro s
      rw [excessFormula_keptShare_flow hB hΨ G lam₁ ρ s x,
        ENNReal.ofReal_mul (excessFormula_keptShare_bounds G lam₁ ρ Ψ x).1]
    _ = ENNReal.ofReal (keptShare G lam₁ ρ Ψ x) *
        (∫⁻ s : ℝ, ENNReal.ofReal (ρ (Ψ s x))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma excessFormula_kept_massPerFlux_le {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    (G lam₁ : ℝ) (ρ : E3 → ℝ) (x : E3) :
    massPerFlux (fun y => keptShare G lam₁ ρ Ψ y * ρ y) Ψ x ≤
      ENNReal.ofReal (lam₁ * muCrit G) := by
  rw [excessFormula_kept_massPerFlux hB hΨ G lam₁ ρ x]
  exact excessFormula_truncation_mass_bound
    (ENNReal.ofReal (lam₁ * muCrit G)) (massPerFlux ρ Ψ x)

private lemma excessFormula_flow_quasiMeasurePreserving {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) :
    QuasiMeasurePreserving (fun p : ℝ × E3 => Ψ p.1 p.2)
      (volume.prod volume) volume := by
  obtain ⟨Φ, hΦ, huniq, hpres, hgroup, hlip, hcont⟩ := flow_facts hB
  have heq : Ψ = Φ := huniq Ψ hΨ
  rw [heq]
  refine ⟨hcont.measurable, ?_⟩
  intro s hs
  let t : Set E3 := toMeasurable volume s
  have htm : MeasurableSet t := measurableSet_toMeasurable _ _
  have ht0 : volume t = 0 := by
    simpa only [t, measure_toMeasurable] using hs
  have hnull :
      (volume.prod volume) ((fun p : ℝ × E3 => Φ p.1 p.2) ⁻¹' t) = 0 := by
    rw [Measure.prod_apply (hcont.measurable htm)]
    change (∫⁻ u : ℝ, volume ((Φ u) ⁻¹' t)) = 0
    have hu : ∀ u : ℝ, volume ((Φ u) ⁻¹' t) = 0 := by
      intro u
      rw [← Measure.map_apply (hpres u).measurable htm, (hpres u).map_eq]
      exact ht0
    simp only [hu, lintegral_zero]
  have hmap :
      (Measure.map (fun p : ℝ × E3 => Φ p.1 p.2) (volume.prod volume)) t = 0 := by
    rw [Measure.map_apply hcont.measurable htm]
    exact hnull
  exact measure_mono_null (subset_toMeasurable volume s) hmap

private lemma excessFormula_massPerFlux_aemeasurable {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ : AEStronglyMeasurable ρ volume) :
    AEMeasurable (massPerFlux ρ Ψ) volume := by
  have hcomp : AEStronglyMeasurable
      (fun p : ℝ × E3 => ρ (Ψ p.1 p.2)) (volume.prod volume) :=
    hρ.comp_quasiMeasurePreserving
      (excessFormula_flow_quasiMeasurePreserving hB hΨ)
  have hcomp' : AEMeasurable
      (fun p : ℝ × E3 => ρ (Ψ p.1 p.2)) (volume.prod volume) :=
    hcomp.aemeasurable
  have hof : AEMeasurable
      (fun p : ℝ × E3 => ENNReal.ofReal (ρ (Ψ p.1 p.2)))
      (volume.prod volume) := by
    have hm : Measurable (fun r : ℝ => ENNReal.ofReal r) := by fun_prop
    exact hm.comp_aemeasurable hcomp'
  change AEMeasurable
    (fun x => ∫⁻ s : ℝ, ENNReal.ofReal (ρ (Ψ s x))) volume
  exact hof.prod_swap.lintegral_prod_right'

private lemma excessFormula_kept_measurable {G lam₁ : ℝ}
    {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ : Integrable ρ) :
    AEStronglyMeasurable
      (fun x => keptShare G lam₁ ρ Ψ x * ρ x) volume := by
  have hμ : AEMeasurable (massPerFlux ρ Ψ) volume :=
    excessFormula_massPerFlux_aemeasurable hB hΨ hρ.aestronglyMeasurable
  have hs : AEMeasurable (keptShare G lam₁ ρ Ψ) volume := by
    unfold keptShare
    fun_prop
  exact hs.aestronglyMeasurable.mul hρ.aestronglyMeasurable

private lemma excessFormula_kept_analytic_bounds {G lam₁ : ℝ}
    (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    AEStronglyMeasurable
        (fun x => keptShare G lam₁ ρ Ψ x * ρ x) volume ∧
      ∀ᵐ x, massPerFlux (fun y => keptShare G lam₁ ρ Ψ y * ρ y) Ψ x ≤
        ENNReal.ofReal (lam₁ * muCrit G) := by
  refine ⟨excessFormula_kept_measurable hB hΨ hρ.integrable, ?_⟩
  exact Filter.Eventually.of_forall
    (excessFormula_kept_massPerFlux_le hB hΨ G lam₁ ρ)

/-- The part of the gas that each line may keep has a loading function with `|h| ≤ √G λ₁`. -/
theorem kept_isLightPart {G lam₁ : ℝ} (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ : IsDensity ρ) : IsLightPart G lam₁ ρ B fun x => keptShare G lam₁ ρ Ψ x * ρ x := by
  obtain ⟨hmeas, hmass⟩ :=
    excessFormula_kept_analytic_bounds hG hlam hB hΨ hρ
  have hb := excessFormula_kept_density_bounds G lam₁ ρ Ψ hρ.nonneg
  have hi : Integrable (fun x => keptShare G lam₁ ρ Ψ x * ρ x) :=
    excessFormula_integrable_of_part_bounds hρ.integrable hmeas hb
  have hess :
      essSup (massPerFlux (fun x => keptShare G lam₁ ρ Ψ x * ρ x) Ψ) volume ≤
        ENNReal.ofReal (lam₁ * muCrit G) := by
    first
    | exact sInf_le hmass
    | exact essSup_le_of_ae_le hmass
    | exact essSup_le_of_ae_le _ hmass
    | apply essSup_le_of_ae_le <;> assumption
  have hfinite :
      essSup (massPerFlux (fun x => keptShare G lam₁ ρ Ψ x * ρ x) Ψ) volume < ⊤ :=
    lt_of_le_of_lt hess (by simp)
  obtain ⟨h, hload, _, hbound, _⟩ :=
    (prove_lemma_loading hG hB hΨ (fun x => (hb x).1) hi).2.2 hfinite
  refine ⟨hmeas, hb, h, hload, ?_⟩
  have hc : 0 ≤ 2 * Real.pi * G := by positivity
  have hcap : 0 ≤ √G * lam₁ :=
    mul_nonneg (Real.sqrt_nonneg G) hlam.le
  filter_upwards [hbound, hmass] with x hx hmx
  have hx' : ENNReal.ofReal |h x| ≤ ENNReal.ofReal (√G * lam₁) := by
    calc
      ENNReal.ofReal |h x| ≤
          ENNReal.ofReal (2 * Real.pi * G) *
            massPerFlux (fun y => keptShare G lam₁ ρ Ψ y * ρ y) Ψ x := hx
      _ ≤ ENNReal.ofReal (2 * Real.pi * G) *
          ENNReal.ofReal (lam₁ * muCrit G) := by
        gcongr
      _ = ENNReal.ofReal (√G * lam₁) := by
        rw [← ENNReal.ofReal_mul hc,
          excessFormula_loading_cap_identity hG lam₁]
  have hxreal := ENNReal.toReal_mono
    (show ENNReal.ofReal (√G * lam₁) ≠ ⊤ from ENNReal.ofReal_ne_top) hx'
  simpa only [ENNReal.toReal_ofReal (abs_nonneg (h x)),
    ENNReal.toReal_ofReal hcap] using hxreal

private lemma excessFormula_lightPart_integrable {G lam₁ : ℝ}
    {ρ ρ₁ : E3 → ℝ} {B : E3 → E3} (hρ : Integrable ρ)
    (hpart : IsLightPart G lam₁ ρ B ρ₁) :
    Integrable ρ₁ := by
  exact excessFormula_integrable_of_part_bounds hρ hpart.1 hpart.2.1

private lemma excessFormula_light_massPerFlux_le {G lam₁ : ℝ}
    (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ ρ₁ : E3 → ℝ} (hρ : Integrable ρ)
    (hpart : IsLightPart G lam₁ ρ B ρ₁) :
    ∀ᵐ x, massPerFlux ρ₁ Ψ x ≤ ENNReal.ofReal (lam₁ * muCrit G) := by
  have hi : Integrable ρ₁ :=
    excessFormula_lightPart_integrable hρ hpart
  obtain ⟨h, hload, hbound⟩ := hpart.2.2
  have hnorm_bound : ∀ᵐ x, ‖h x‖ ≤ √G * lam₁ := by
    simpa only [Real.norm_eq_abs] using hbound
  have hnorm : eLpNorm h ∞ volume ≤ ENNReal.ofReal (√G * lam₁) := by
    first
    | rw [eLpNorm_exponent_top hload.bounded.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound hnorm_bound
    | simpa [eLpNorm, hload.bounded.aestronglyMeasurable] using
        (eLpNormEssSup_le_of_ae_bound hnorm_bound)
  have hload_flux :=
    (prove_lemma_loading hG hB hΨ (fun x => (hpart.2.1 x).1) hi).2.1 h hload
  have hc_pos : 0 < (2 * Real.pi * G : ℝ) := by positivity
  have hc0 : ENNReal.ofReal (2 * Real.pi * G) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hc_pos)
  have hprod :
      ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ₁ Ψ) volume ≤
        ENNReal.ofReal (2 * Real.pi * G) *
          ENNReal.ofReal (lam₁ * muCrit G) := by
    calc
      _ ≤ ENNReal.ofReal (√G * lam₁) := hload_flux.trans hnorm
      _ = _ := by
        rw [← ENNReal.ofReal_mul hc_pos.le,
          excessFormula_loading_cap_identity hG lam₁]
  have hcancel :
      (1 / ENNReal.ofReal (2 * Real.pi * G)) *
        ENNReal.ofReal (2 * Real.pi * G) = 1 :=
    ENNReal.div_mul_cancel hc0 ENNReal.ofReal_ne_top
  have hess :
      essSup (massPerFlux ρ₁ Ψ) volume ≤ ENNReal.ofReal (lam₁ * muCrit G) := by
    calc
      essSup (massPerFlux ρ₁ Ψ) volume =
          (1 / ENNReal.ofReal (2 * Real.pi * G)) *
            (ENNReal.ofReal (2 * Real.pi * G) *
              essSup (massPerFlux ρ₁ Ψ) volume) := by
        rw [← mul_assoc, hcancel, one_mul]
      _ ≤ (1 / ENNReal.ofReal (2 * Real.pi * G)) *
          (ENNReal.ofReal (2 * Real.pi * G) *
            ENNReal.ofReal (lam₁ * muCrit G)) := by
        gcongr
      _ = ENNReal.ofReal (lam₁ * muCrit G) := by
        rw [← mul_assoc, hcancel, one_mul]
  filter_upwards [ENNReal.ae_le_essSup (massPerFlux ρ₁ Ψ)] with x hx
  exact hx.trans hess

private lemma excessFormula_lintegral_kept (G lam₁ : ℝ)
    (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) :
    (∫⁻ x, ENNReal.ofReal (keptShare G lam₁ ρ Ψ x * ρ x)) =
      ∫⁻ x, min (1 : ℝ≥0∞)
          (ENNReal.ofReal (lam₁ * muCrit G) / massPerFlux ρ Ψ x) *
        ENNReal.ofReal (ρ x) := by
  apply lintegral_congr
  intro x
  have hmin :
      min (1 : ℝ≥0∞)
        (ENNReal.ofReal (lam₁ * muCrit G) / massPerFlux ρ Ψ x) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (by simp))
  rw [ENNReal.ofReal_mul (excessFormula_keptShare_bounds G lam₁ ρ Ψ x).1]
  unfold keptShare
  rw [ENNReal.ofReal_toReal hmin]

private lemma excessFormula_lintegral_flow {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    (F : E3 → ℝ≥0∞) (t : ℝ) :
    (∫⁻ x, F (Ψ t x)) = ∫⁻ x, F x := by
  obtain ⟨Φ, hΦ, huniq, hpres, hgroup, hlip, hcont⟩ := flow_facts hB
  have heq : Ψ = Φ := huniq Ψ hΨ
  subst Ψ
  let e : E3 ≃ₜ E3 :=
    { toEquiv :=
        { toFun := Φ t
          invFun := Φ (-t)
          left_inv := by
            intro x
            rw [← hgroup, neg_add_cancel, hΦ.zero]
          right_inv := by
            intro x
            rw [← hgroup, add_neg_cancel, hΦ.zero] }
      continuous_toFun := (hlip t).choose_spec.continuous
      continuous_invFun := (hlip (-t)).choose_spec.continuous }
  exact (hpres t).lintegral_comp_emb e.measurableEmbedding F

private lemma excessFormula_lintegral_neg (F : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ, F (-t)) = ∫⁻ t : ℝ, F t := by
  let e : ℝ ≃ₜ ℝ :=
    { toEquiv :=
        { toFun := fun t => -t
          invFun := fun t => -t
          left_inv := by intro t; exact neg_neg t
          right_inv := by intro t; exact neg_neg t }
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
    e.measurableEmbedding F

private lemma excessFormula_mass_expand {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {f g w : E3 → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hw : AEStronglyMeasurable w volume) :
    (∫⁻ x, ENNReal.ofReal (g x * w x) * massPerFlux f Ψ x) =
      ∫⁻ t : ℝ, ∫⁻ x : E3,
        ENNReal.ofReal (g x * w x) * ENNReal.ofReal (f (Ψ t x)) := by
  have ho : Measurable (fun r : ℝ => ENNReal.ofReal r) := by fun_prop
  have hgw : AEMeasurable (fun x => ENNReal.ofReal (g x * w x)) volume :=
    ho.comp_aemeasurable (hg.mul hw).aemeasurable
  have hflow : AEStronglyMeasurable
      (fun p : ℝ × E3 => f (Ψ p.1 p.2)) (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving
      (excessFormula_flow_quasiMeasurePreserving hB hΨ)
  have hF : AEMeasurable
      (fun p : ℝ × E3 => ENNReal.ofReal (f (Ψ p.1 p.2)))
      (volume.prod volume) :=
    ho.comp_aemeasurable hflow.aemeasurable
  have hgw' : AEMeasurable
      (fun p : E3 × ℝ => ENNReal.ofReal (g p.1 * w p.1))
      (volume.prod volume) := by
    first
    | exact hgw.comp_fst
    | fun_prop
  have hK : AEMeasurable
      (fun p : E3 × ℝ =>
        ENNReal.ofReal (g p.1 * w p.1) *
          ENNReal.ofReal (f (Ψ p.2 p.1))) (volume.prod volume) :=
    hgw'.mul hF.prod_swap
  calc
    (∫⁻ x, ENNReal.ofReal (g x * w x) * massPerFlux f Ψ x) =
        ∫⁻ x : E3, ∫⁻ t : ℝ,
          ENNReal.ofReal (g x * w x) * ENNReal.ofReal (f (Ψ t x)) := by
      apply lintegral_congr
      intro x
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t : ℝ, ∫⁻ x : E3,
        ENNReal.ofReal (g x * w x) * ENNReal.ofReal (f (Ψ t x)) :=
      lintegral_lintegral_swap hK

private lemma excessFormula_weighted_mass_exchange {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {f g w : E3 → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hw : AEStronglyMeasurable w volume)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hwinv : ∀ t x, w (Ψ t x) = w x) :
    (∫⁻ x, ENNReal.ofReal (g x * w x) * massPerFlux f Ψ x) =
      ∫⁻ x, ENNReal.ofReal (f x * w x) * massPerFlux g Ψ x := by
  have hgroup : ∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x) := by
    obtain ⟨Φ, hΦ, huniq, hpres, hgroup, hlip, hcont⟩ := flow_facts hB
    have heq : Ψ = Φ := huniq Ψ hΨ
    simpa only [heq] using hgroup
  rw [excessFormula_mass_expand hB hΨ hf hg hw,
    excessFormula_mass_expand hB hΨ hg hf hw]
  calc
    (∫⁻ t : ℝ, ∫⁻ x : E3,
        ENNReal.ofReal (g x * w x) * ENNReal.ofReal (f (Ψ t x))) =
        ∫⁻ t : ℝ, ∫⁻ x : E3,
          ENNReal.ofReal (f x * w x) *
            ENNReal.ofReal (g (Ψ (-t) x)) := by
      apply lintegral_congr
      intro t
      calc
        (∫⁻ x : E3,
            ENNReal.ofReal (g x * w x) *
              ENNReal.ofReal (f (Ψ t x))) =
            ∫⁻ x : E3,
              ENNReal.ofReal (g (Ψ (-t) x) * w (Ψ (-t) x)) *
                ENNReal.ofReal (f (Ψ t (Ψ (-t) x))) :=
          (excessFormula_lintegral_flow hB hΨ
            (fun x =>
              ENNReal.ofReal (g x * w x) *
                ENNReal.ofReal (f (Ψ t x))) (-t)).symm
        _ = ∫⁻ x : E3,
            ENNReal.ofReal (f x * w x) *
              ENNReal.ofReal (g (Ψ (-t) x)) := by
          apply lintegral_congr
          intro x
          have hc : Ψ t (Ψ (-t) x) = x := by
            rw [← hgroup, add_neg_cancel, hΨ.zero]
          rw [hc, hwinv (-t) x,
            ENNReal.ofReal_mul (hg₀ (Ψ (-t) x)),
            ENNReal.ofReal_mul (hf₀ x)]
          ac_rfl
    _ = ∫⁻ t : ℝ, ∫⁻ x : E3,
        ENNReal.ofReal (f x * w x) * ENNReal.ofReal (g (Ψ t x)) :=
      excessFormula_lintegral_neg
        (fun t : ℝ => ∫⁻ x : E3,
          ENNReal.ofReal (f x * w x) * ENNReal.ofReal (g (Ψ t x)))

private lemma excessFormula_ae_lt_top {F : E3 → ℝ≥0∞}
    (hm : AEMeasurable F volume)
    (hi : (∫⁻ x, F x) ≠ ⊤) :
    ∀ᵐ x, F x < ⊤ := by
  have hi' : (∫⁻ x, hm.mk F x) ≠ ⊤ := by
    rw [← lintegral_congr_ae hm.ae_eq_mk]
    exact hi
  have hmk := ae_lt_top hm.measurable_mk hi'
  filter_upwards [hm.ae_eq_mk, hmk] with x hx hlt
  rw [hx]
  exact hlt

private lemma excessFormula_flux_cap_vanishes_at_infinity
    {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {f g : E3 → ℝ} (hf : Integrable f)
    (hg : AEStronglyMeasurable g volume)
    (hfg : ∀ x, 0 ≤ g x ∧ g x ≤ f x)
    {a : ℝ} (ha : 0 < a)
    (hflux : ∀ᵐ x, massPerFlux g Ψ x ≤ ENNReal.ofReal a) :
    ∀ᵐ x, massPerFlux f Ψ x = ⊤ → g x = 0 := by
  have hf₀ : ∀ x, 0 ≤ f x :=
    fun x => (hfg x).1.trans (hfg x).2
  have hexchange :
      (∫⁻ x, ENNReal.ofReal (g x) * massPerFlux f Ψ x) =
        ∫⁻ x, ENNReal.ofReal (f x) * massPerFlux g Ψ x := by
    simpa only [mul_one] using
      (excessFormula_weighted_mass_exchange hB hΨ
        (w := fun _ => (1 : ℝ))
        hf.aestronglyMeasurable hg aestronglyMeasurable_const
        hf₀ (fun x => (hfg x).1) (fun _ _ => rfl))
  have hmoment_le :
      (∫⁻ x, ENNReal.ofReal (g x) * massPerFlux f Ψ x) ≤
        ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (f x) := by
    rw [hexchange]
    calc
      (∫⁻ x, ENNReal.ofReal (f x) * massPerFlux g Ψ x) ≤
          ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (f x) := by
        apply lintegral_mono_ae
        filter_upwards [hflux] with x hx
        calc
          ENNReal.ofReal (f x) * massPerFlux g Ψ x ≤
              ENNReal.ofReal (f x) * ENNReal.ofReal a := by
            gcongr
          _ = ENNReal.ofReal a * ENNReal.ofReal (f x) := mul_comm _ _
      _ = ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (f x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hfinite_rhs :
      ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (f x)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf
      (Filter.Eventually.of_forall hf₀), ← ENNReal.ofReal_mul ha.le]
    exact ENNReal.ofReal_lt_top
  have hmoment_meas : AEMeasurable
      (fun x => ENNReal.ofReal (g x) * massPerFlux f Ψ x) volume := by
    have ho : Measurable (fun r : ℝ => ENNReal.ofReal r) := by fun_prop
    exact (ho.comp_aemeasurable hg.aemeasurable).mul
      (excessFormula_massPerFlux_aemeasurable hB hΨ hf.aestronglyMeasurable)
  have hmoment_ae :
      ∀ᵐ x, ENNReal.ofReal (g x) * massPerFlux f Ψ x < ⊤ :=
    excessFormula_ae_lt_top hmoment_meas
      (ne_of_lt (hmoment_le.trans_lt hfinite_rhs))
  filter_upwards [hmoment_ae] with x hx htop
  by_contra hne
  have hg_ne : ENNReal.ofReal (g x) ≠ 0 := by
    intro hz
    have hle : g x ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
    exact hne (le_antisymm hle (hfg x).1)
  have hprod_top :
      ENNReal.ofReal (g x) * massPerFlux f Ψ x = ⊤ := by
    simp [htop, hg_ne]
  exact (ne_of_lt hx) hprod_top

private lemma excessFormula_density_vanishes_at_zero_flux
    {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {f : E3 → ℝ} (hf : AEStronglyMeasurable f volume)
    (hf₀ : ∀ x, 0 ≤ f x) :
    ∀ᵐ x, massPerFlux f Ψ x = 0 → f x = 0 := by
  let w : E3 → ℝ := fun x => if massPerFlux f Ψ x = 0 then 1 else 0
  have hμ : AEMeasurable (massPerFlux f Ψ) volume :=
    excessFormula_massPerFlux_aemeasurable hB hΨ hf
  have hstep : Measurable
      (fun r : ℝ≥0∞ => if r = 0 then (1 : ℝ) else 0) := by
    first
    | exact Measurable.ite (measurableSet_singleton 0)
        measurable_const measurable_const
    | exact measurable_const.ite (measurableSet_singleton 0) measurable_const
    | fun_prop
  have hw : AEStronglyMeasurable w volume :=
    (hstep.comp_aemeasurable hμ).aestronglyMeasurable
  have hwinv : ∀ t x, w (Ψ t x) = w x := by
    intro t x
    dsimp [w]
    rw [massPerFlux_flow hB hΨ f t x]
  have hmoment_zero :
      (∫⁻ x, ENNReal.ofReal (f x * w x) *
        massPerFlux (fun _ : E3 => (1 : ℝ)) Ψ x) = 0 := by
    rw [excessFormula_weighted_mass_exchange hB hΨ
      (f := fun _ : E3 => (1 : ℝ)) (g := f) (w := w)
      aestronglyMeasurable_const hf hw
      (fun _ => zero_le_one) hf₀ hwinv]
    calc
      (∫⁻ x, ENNReal.ofReal (1 * w x) * massPerFlux f Ψ x) =
          ∫⁻ _ : E3, (0 : ℝ≥0∞) := by
        apply lintegral_congr
        intro x
        by_cases hz : massPerFlux f Ψ x = 0
        · simp [hz]
        · simp [w, hz]
      _ = 0 := by simp
  have hmoment_meas : AEMeasurable
      (fun x => ENNReal.ofReal (f x * w x) *
        massPerFlux (fun _ : E3 => (1 : ℝ)) Ψ x) volume := by
    have ho : Measurable (fun r : ℝ => ENNReal.ofReal r) := by fun_prop
    exact (ho.comp_aemeasurable (hf.mul hw).aemeasurable).mul
      (excessFormula_massPerFlux_aemeasurable hB hΨ
        aestronglyMeasurable_const)
  have hfinite :
      ∀ᵐ x, ENNReal.ofReal (f x * w x) *
        massPerFlux (fun _ : E3 => (1 : ℝ)) Ψ x < ⊤ :=
    excessFormula_ae_lt_top hmoment_meas (by rw [hmoment_zero]; simp)
  filter_upwards [hfinite] with x hx hz
  have hconstant :
      massPerFlux (fun _ : E3 => (1 : ℝ)) Ψ x = ⊤ := by
    simp [massPerFlux]
  have hx' : ENNReal.ofReal (f x) * (⊤ : ℝ≥0∞) < ⊤ := by
    simpa only [w, if_pos hz, mul_one, hconstant] using hx
  by_contra hne
  have hfn : ENNReal.ofReal (f x) ≠ 0 := by
    intro he
    exact hne (le_antisymm (ENNReal.ofReal_eq_zero.mp he) (hf₀ x))
  have htop : ENNReal.ofReal (f x) * (⊤ : ℝ≥0∞) = ⊤ := by
    simp [hfn]
  exact (ne_of_lt hx') htop

private lemma excessFormula_inverse_flux_bound (μ ν a : ℝ≥0∞)
    (hmono : ν ≤ μ) (hcap : ν ≤ a) :
    ENNReal.ofReal (μ⁻¹).toReal * ν ≤ min 1 (a / μ) := by
  by_cases hz : μ = 0
  · simp only [hz, ENNReal.inv_zero, ENNReal.toReal_top,
      ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  by_cases ht : μ = ⊤
  · simp only [ht, ENNReal.inv_top, ENNReal.toReal_zero,
      ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  have hinv : μ⁻¹ ≠ ⊤ := by
    first
    | exact ENNReal.inv_ne_top.mpr hz
    | simpa only [ne_eq, ENNReal.inv_eq_top] using hz
  have hcancel : μ⁻¹ * μ = 1 := by
    simpa only [one_div] using
      (show (1 / μ) * μ = 1 from ENNReal.div_mul_cancel hz ht)
  rw [ENNReal.ofReal_toReal hinv]
  apply le_min
  · calc
      μ⁻¹ * ν ≤ μ⁻¹ * μ := by
        gcongr <;> exact hmono
      _ = 1 := hcancel
  · calc
      μ⁻¹ * ν ≤ μ⁻¹ * a := by
        gcongr <;> exact hcap
      _ = a / μ := by rw [div_eq_mul_inv, mul_comm]

private lemma excessFormula_lintegral_le_truncation_of_flux_bound
    {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {f g : E3 → ℝ} (hf : Integrable f)
    (hg : AEStronglyMeasurable g volume)
    (hfg : ∀ x, 0 ≤ g x ∧ g x ≤ f x)
    {a : ℝ} (ha : 0 < a)
    (hflux : ∀ᵐ x, massPerFlux g Ψ x ≤ ENNReal.ofReal a) :
    (∫⁻ x, ENNReal.ofReal (g x)) ≤
      ∫⁻ x, min (1 : ℝ≥0∞)
          (ENNReal.ofReal a / massPerFlux f Ψ x) *
        ENNReal.ofReal (f x) := by
  have hvanish :
      ∀ᵐ x, massPerFlux f Ψ x = ⊤ → g x = 0 :=
    excessFormula_flux_cap_vanishes_at_infinity hB hΨ hf hg hfg ha hflux
  have hmono : ∀ x, massPerFlux g Ψ x ≤ massPerFlux f Ψ x := by
    intro x
    apply lintegral_mono
    intro t
    exact ENNReal.ofReal_le_ofReal (hfg (Ψ t x)).2
  have hf₀ : ∀ x, 0 ≤ f x :=
    fun x => (hfg x).1.trans (hfg x).2
  have hzero : ∀ᵐ x, massPerFlux f Ψ x = 0 → f x = 0 :=
    excessFormula_density_vanishes_at_zero_flux hB hΨ
      hf.aestronglyMeasurable hf₀
  have hμ : AEMeasurable (massPerFlux f Ψ) volume :=
    excessFormula_massPerFlux_aemeasurable hB hΨ hf.aestronglyMeasurable
  let w : E3 → ℝ := fun x => ((massPerFlux f Ψ x)⁻¹).toReal
  have hw : AEStronglyMeasurable w volume := by
    have hwae : AEMeasurable w volume := by
      dsimp [w]
      fun_prop
    exact hwae.aestronglyMeasurable
  have hwinv : ∀ t x, w (Ψ t x) = w x := by
    intro t x
    dsimp [w]
    rw [massPerFlux_flow hB hΨ f t x]
  have hw_id :
      (∫⁻ x, ENNReal.ofReal (g x)) =
        ∫⁻ x, ENNReal.ofReal (g x * w x) * massPerFlux f Ψ x := by
    apply lintegral_congr_ae
    filter_upwards [hzero, hvanish] with x hxzero hxtop
    by_cases hz : massPerFlux f Ψ x = 0
    · have hfzero : f x = 0 := hxzero hz
      have hle : g x ≤ 0 := by
        simpa only [hfzero] using (hfg x).2
      have hgzero : g x = 0 := le_antisymm hle (hfg x).1
      simp only [hgzero, ENNReal.ofReal_zero, zero_mul]
    · by_cases ht : massPerFlux f Ψ x = ⊤
      · simp only [hxtop ht, ENNReal.ofReal_zero, zero_mul]
      · have hinv : (massPerFlux f Ψ x)⁻¹ ≠ ⊤ := by
          first
          | exact ENNReal.inv_ne_top.mpr hz
          | simpa only [ne_eq, ENNReal.inv_eq_top] using hz
        have hcancel :
            (massPerFlux f Ψ x)⁻¹ * massPerFlux f Ψ x = 1 := by
          simpa only [one_div] using
            (show (1 / massPerFlux f Ψ x) * massPerFlux f Ψ x = 1 from
              ENNReal.div_mul_cancel hz ht)
        rw [ENNReal.ofReal_mul (hfg x).1]
        change ENNReal.ofReal (g x) =
          ENNReal.ofReal (g x) *
            ENNReal.ofReal ((massPerFlux f Ψ x)⁻¹).toReal *
              massPerFlux f Ψ x
        rw [ENNReal.ofReal_toReal hinv, mul_assoc, hcancel, mul_one]
  calc
    (∫⁻ x, ENNReal.ofReal (g x)) =
        ∫⁻ x, ENNReal.ofReal (g x * w x) * massPerFlux f Ψ x := hw_id
    _ = ∫⁻ x, ENNReal.ofReal (f x * w x) * massPerFlux g Ψ x :=
      excessFormula_weighted_mass_exchange hB hΨ
        hf.aestronglyMeasurable hg hw hf₀ (fun x => (hfg x).1) hwinv
    _ ≤ ∫⁻ x, min (1 : ℝ≥0∞)
          (ENNReal.ofReal a / massPerFlux f Ψ x) *
            ENNReal.ofReal (f x) := by
      apply lintegral_mono_ae
      filter_upwards [hflux] with x hx
      rw [ENNReal.ofReal_mul (hf₀ x)]
      calc
        ENNReal.ofReal (f x) * ENNReal.ofReal (w x) * massPerFlux g Ψ x =
            ENNReal.ofReal (f x) *
              (ENNReal.ofReal (w x) * massPerFlux g Ψ x) :=
          mul_assoc _ _ _
        _ ≤ ENNReal.ofReal (f x) *
            min 1 (ENNReal.ofReal a / massPerFlux f Ψ x) := by
          have hbound :
              ENNReal.ofReal (w x) * massPerFlux g Ψ x ≤
                min 1 (ENNReal.ofReal a / massPerFlux f Ψ x) :=
            excessFormula_inverse_flux_bound
              (massPerFlux f Ψ x) (massPerFlux g Ψ x)
              (ENNReal.ofReal a) (hmono x) hx
          gcongr 1 <;> exact hbound
        _ = min 1 (ENNReal.ofReal a / massPerFlux f Ψ x) *
            ENNReal.ofReal (f x) := mul_comm _ _

private lemma excessFormula_light_mass_le_kept_mass {G lam₁ : ℝ}
    (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3}
    (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {ρ₁ : E3 → ℝ}
    (hpart : IsLightPart G lam₁ ρ B ρ₁) :
    (∫ x, ρ₁ x) ≤ ∫ x, keptShare G lam₁ ρ Ψ x * ρ x := by
  have hi : Integrable ρ₁ :=
    excessFormula_lightPart_integrable hρ.integrable hpart
  have hkmeas : AEStronglyMeasurable
      (fun x => keptShare G lam₁ ρ Ψ x * ρ x) volume :=
    excessFormula_kept_measurable hB hΨ hρ.integrable
  have hkb := excessFormula_kept_density_bounds G lam₁ ρ Ψ hρ.nonneg
  have hkint : Integrable (fun x => keptShare G lam₁ ρ Ψ x * ρ x) :=
    excessFormula_integrable_of_part_bounds hρ.integrable hkmeas hkb
  have hflux :
      ∀ᵐ x, massPerFlux ρ₁ Ψ x ≤ ENNReal.ofReal (lam₁ * muCrit G) :=
    excessFormula_light_massPerFlux_le hG hB hΨ hρ.integrable hpart
  have hcap : 0 < lam₁ * muCrit G := by
    unfold muCrit
    positivity
  have hlin :=
    excessFormula_lintegral_le_truncation_of_flux_bound hB hΨ
      hρ.integrable hpart.1 hpart.2.1 hcap hflux
  rw [← excessFormula_lintegral_kept G lam₁ ρ Ψ] at hlin
  have hi_nonneg : 0 ≤ᵐ[volume] ρ₁ :=
    Filter.Eventually.of_forall (fun x => (hpart.2.1 x).1)
  have hk_nonneg :
      0 ≤ᵐ[volume] (fun x => keptShare G lam₁ ρ Ψ x * ρ x) :=
    Filter.Eventually.of_forall (fun x => (hkb x).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hi_nonneg,
    ← ofReal_integral_eq_lintegral_ofReal hkint hk_nonneg] at hlin
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  have hi0 : 0 ≤ ∫ x, ρ₁ x :=
    integral_nonneg (fun x => (hpart.2.1 x).1)
  have hk0 : 0 ≤ ∫ x, keptShare G lam₁ ρ Ψ x * ρ x :=
    integral_nonneg (fun x => (hkb x).1)
  simpa only [ENNReal.toReal_ofReal hi0, ENNReal.toReal_ofReal hk0] using hreal

private lemma excessFormula_residual_bddBelow (G lam₁ : ℝ)
    (ρ : E3 → ℝ) (B : E3 → E3) :
    BddBelow {m : ℝ | ∃ ρ₁ : E3 → ℝ,
      IsLightPart G lam₁ ρ B ρ₁ ∧ m = ∫ x, (ρ x - ρ₁ x)} := by
  refine ⟨0, ?_⟩
  intro m hm
  rcases hm with ⟨ρ₁, hpart, hm⟩
  rw [hm]
  exact integral_nonneg (fun x => sub_nonneg.mpr (hpart.2.1 x).2)

theorem prove_excessMass_eq {G lam₁ : ℝ} (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    excessMass G lam₁ ρ B = ∫ x, (1 - keptShare G lam₁ ρ Ψ x) * ρ x := by
  let ρk : E3 → ℝ := fun x => keptShare G lam₁ ρ Ψ x * ρ x
  have hk : IsLightPart G lam₁ ρ B ρk :=
    kept_isLightPart hG hlam hB hΨ hρ
  have hkint : Integrable ρk :=
    excessFormula_lightPart_integrable hρ.integrable hk
  let S : Set ℝ := {m : ℝ | ∃ ρ₁ : E3 → ℝ,
    IsLightPart G lam₁ ρ B ρ₁ ∧ m = ∫ x, (ρ x - ρ₁ x)}
  have hS_bdd : BddBelow S :=
    excessFormula_residual_bddBelow G lam₁ ρ B
  have hS_nonempty : S.Nonempty := by
    refine ⟨∫ x, (ρ x - ρk x), ?_⟩
    exact ⟨ρk, hk, rfl⟩
  have hcand :
      (∫ x, (ρ x - ρk x)) =
        ∫ x, (1 - keptShare G lam₁ ρ Ψ x) * ρ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [ρk]
    ring
  change sInf S = ∫ x, (1 - keptShare G lam₁ ρ Ψ x) * ρ x
  apply le_antisymm
  · calc
      sInf S ≤ ∫ x, (ρ x - ρk x) :=
        csInf_le hS_bdd ⟨ρk, hk, rfl⟩
      _ = ∫ x, (1 - keptShare G lam₁ ρ Ψ x) * ρ x := hcand
  · apply le_csInf hS_nonempty
    intro m hm
    rcases hm with ⟨ρ₁, hpart, hm⟩
    have hi₁ : Integrable ρ₁ :=
      excessFormula_lightPart_integrable hρ.integrable hpart
    have hmass : (∫ x, ρ₁ x) ≤ ∫ x, ρk x :=
      excessFormula_light_mass_le_kept_mass hG hlam hB hΨ hρ hpart
    rw [hm, ← hcand, integral_sub hρ.integrable hkint,
      integral_sub hρ.integrable hi₁]
    exact sub_le_sub_left hmass _

end MagneticThreshold

end
