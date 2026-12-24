/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.LipTest
public import MagneticThreshold.Proofs.Flow

/-! # Lemma 1: loading functions and the mass per flux -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma flow_props {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) :
    (∀ s, MeasurePreserving (Ψ s) volume volume) ∧
    (∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x)) ∧
    (∀ s, ∃ K : ℝ≥0, LipschitzWith K (Ψ s)) ∧
    Continuous (fun p : ℝ × E3 => Ψ p.1 p.2) := by
  obtain ⟨Ψ₀, _, huniq, hmp, hgrp, hlip, hcont⟩ := flow_facts hB
  rcases huniq Ψ hΨ with rfl
  exact ⟨hmp, hgrp, hlip, hcont⟩

private def flowHomeomorph {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) (s : ℝ) :
    E3 ≃ₜ E3 where
  toFun := Ψ s
  invFun := Ψ (-s)
  left_inv x := by
    obtain ⟨_, hgrp, _, _⟩ := flow_props hB hΨ
    rw [← hgrp, neg_add_cancel, hΨ.zero]
  right_inv x := by
    obtain ⟨_, hgrp, _, _⟩ := flow_props hB hΨ
    rw [← hgrp, add_neg_cancel, hΨ.zero]
  continuous_toFun := by
    obtain ⟨_, _, _, hcont⟩ := flow_props hB hΨ
    exact hcont.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    obtain ⟨_, _, _, hcont⟩ := flow_props hB hΨ
    exact hcont.comp (continuous_const.prodMk continuous_id)

/-- The mass per flux is constant on the lines. -/
theorem massPerFlux_flow {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) (ρ : E3 → ℝ) (t : ℝ) (x : E3) :
    massPerFlux ρ Ψ (Ψ t x) = massPerFlux ρ Ψ x := by
  obtain ⟨_, hgrp, _, _⟩ := flow_props hB hΨ
  simp only [massPerFlux, ← hgrp]
  exact lintegral_add_right_eq_self (fun s => ENNReal.ofReal (ρ (Ψ s x))) t

private lemma exists_bound_of_hasCompactSupport {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_right _ _)
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (subset_tsupport f hne)
    rw [hfx, norm_zero]
    exact le_max_left _ _

private lemma hasCompactSupport_comp_flow {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {φ : E3 → ℝ} (hs : HasCompactSupport φ) (s : ℝ) :
    HasCompactSupport (fun x => φ (Ψ s x)) := by
  obtain ⟨_, hgrp, _, _⟩ := flow_props hB hΨ
  have hsub : tsupport (fun x => φ (Ψ s x)) ⊆ Ψ (-s) '' tsupport φ := by
    refine closure_minimal ?_ (hs.isCompact.image (flowHomeomorph hB hΨ (-s)).continuous).isClosed
    intro x hx
    refine ⟨Ψ s x, subset_tsupport φ hx, ?_⟩
    rw [← hgrp, neg_add_cancel, hΨ.zero]
  exact (hs.isCompact.image (flowHomeomorph hB hΨ (-s)).continuous).of_isClosed_subset (isClosed_tsupport _) hsub

private lemma flow_dist_le {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s x, ‖Ψ s x - x‖ ≤ M * |s| := by
  obtain ⟨C, hC⟩ := hB.bounded
  let K : ℝ≥0 := Real.toNNReal (max 0 C)
  have hK : (K : ℝ) = max 0 C := Real.coe_toNNReal _ (le_max_left _ _)
  refine ⟨(K : ℝ), K.coe_nonneg, fun s x => ?_⟩
  have hdiff : Differentiable ℝ (fun t => Ψ t x) := fun t => (hΨ.deriv t x).differentiableAt
  have hlip : LipschitzWith K (fun t => Ψ t x) :=
    lipschitzWith_of_nnnorm_deriv_le hdiff fun t => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, hK, (hΨ.deriv t x).deriv]
      exact (hC _).trans (le_max_right _ _)
  simpa [dist_eq_norm, hΨ.zero, Real.norm_eq_abs] using hlip.dist_le_mul s 0

private lemma test_lipschitz {φ : E3 → ℝ} (hφ : IsTest φ) : ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hfd_cont : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have hfd_supp : HasCompactSupport (fderiv ℝ φ) := hφ.2.fderiv ℝ
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_hasCompactSupport hfd_cont hfd_supp
  refine ⟨Real.toNNReal C, lipschitzWith_of_nnnorm_fderiv_le hdiff fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal C hC0]
  exact hC x

private lemma massPerFlux_congr_ae {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ₁ ρ₂ : E3 → ℝ} (hρ : ρ₁ =ᵐ[volume] ρ₂) :
    massPerFlux ρ₁ Ψ =ᵐ[volume] massPerFlux ρ₂ Ψ := by
  obtain ⟨hmp, _, _, hcont⟩ := flow_props hB hΨ
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hρ)
  let f : E3 × ℝ → ℝ≥0∞ := fun p => N.indicator (fun _ => 1) (Ψ p.2 p.1)
  have hf : Measurable f := (measurable_const.indicator hNm).comp (hcont.comp continuous_swap).measurable
  have hzero : ∫⁻ x, ∫⁻ s, f (x, s) = 0 := by
    rw [lintegral_lintegral_swap hf.aemeasurable]
    have hslice : ∀ s : ℝ, ∫⁻ x, f (x, s) = 0 := fun s => by
      have heq : ∀ x, f (x, s) = (Ψ s ⁻¹' N).indicator (1 : E3 → ℝ≥0∞) x := fun x => by
        by_cases hx : Ψ s x ∈ N <;> simp [f, hx]
      simp_rw [heq]
      rw [lintegral_indicator_one ((hmp s).measurable hNm), ← Measure.map_apply (hmp s).measurable hNm,
        (hmp s).map_eq, hN0]
    simp [hslice]
  have hae : ∀ᵐ x, ∫⁻ s, f (x, s) = 0 := (lintegral_eq_zero_iff hf.lintegral_prod_right').mp hzero
  filter_upwards [hae] with x hx
  have hfx : Measurable (fun s => f (x, s)) := hf.comp (measurable_const.prodMk measurable_id)
  have hs : ∀ᵐ s, f (x, s) = 0 := (lintegral_eq_zero_iff hfx).mp hx
  refine lintegral_congr_ae ?_
  filter_upwards [hs] with s hsx
  have hnotN : Ψ s x ∉ N := by
    intro hmem
    simp [f, hmem] at hsx
  have heq : ρ₁ (Ψ s x) = ρ₂ (Ψ s x) := by
    by_contra hne
    exact hnotN (hsub hne)
  rw [heq]

private lemma isLoading_congr_ae {G : ℝ} {B : E3 → E3} {ρ₁ ρ₂ h : E3 → ℝ} (hρ : ρ₁ =ᵐ[volume] ρ₂)
    (hh : IsLoading G ρ₁ B h) : IsLoading G ρ₂ B h := by
  refine ⟨hh.bounded, hh.div_eq.1, ?_, ?_⟩
  · intro x
    obtain ⟨s, hs, hint⟩ := hh.div_eq.2.1 x
    exact ⟨s, hs, hint.congr (ae_restrict_of_ae (hρ.mono fun y hy => by simp [hy]))⟩
  · intro φ hφ
    rw [hh.div_eq.2.2 φ hφ]
    congr 1
    exact integral_congr_ae (hρ.mono fun x hx => by simp [hx])

private lemma massPerFlux_measurable {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) :
    Measurable (massPerFlux ρ Ψ) := by
  obtain ⟨_, _, _, hcont⟩ := flow_props hB hΨ
  exact (ENNReal.measurable_ofReal.comp (hρm.comp (hcont.comp continuous_swap).measurable)).lintegral_prod_right'

private def halfNeg (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (x : E3) : ℝ≥0∞ :=
  ∫⁻ s in Iio (0 : ℝ), ENNReal.ofReal (ρ (Ψ s x))

private def halfPos (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (x : E3) : ℝ≥0∞ :=
  ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (ρ (Ψ s x))

private def loadingFun (G : ℝ) (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (x : E3) : ℝ :=
  if massPerFlux ρ Ψ x ≤ essSup (massPerFlux ρ Ψ) volume then
    2 * Real.pi * G * ((halfNeg ρ Ψ x).toReal - (halfPos ρ Ψ x).toReal)
  else 0

private lemma halfNeg_add_halfPos (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (x : E3) :
    halfNeg ρ Ψ x + halfPos ρ Ψ x = massPerFlux ρ Ψ x := by
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ici (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1 h2
  have hunion : Iio (0 : ℝ) ∪ Ici (0 : ℝ) = univ := by
    ext s; simp [lt_or_ge]
  rw [halfNeg, halfPos, ← lintegral_add_measure, ← Measure.restrict_union hdisj measurableSet_Ici, hunion,
    Measure.restrict_univ]
  rfl

private lemma loadingFun_measurable {G : ℝ} {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) :
    Measurable (loadingFun G ρ Ψ) := by
  obtain ⟨_, _, _, hcont⟩ := flow_props hB hΨ
  have hf : Measurable (fun p : E3 × ℝ => ENNReal.ofReal (ρ (Ψ p.2 p.1))) :=
    ENNReal.measurable_ofReal.comp (hρm.comp (hcont.comp continuous_swap).measurable)
  have hμ : Measurable (massPerFlux ρ Ψ) := massPerFlux_measurable hB hΨ hρm
  have hneg : Measurable (halfNeg ρ Ψ) := hf.lintegral_prod_right'
  have hpos : Measurable (halfPos ρ Ψ) := hf.lintegral_prod_right'
  exact Measurable.ite (measurableSet_le hμ measurable_const)
    (measurable_const.mul ((ENNReal.measurable_toReal.comp hneg).sub (ENNReal.measurable_toReal.comp hpos)))
    measurable_const

private lemma loadingFun_abs_le_toReal {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} {Ψ : ℝ → E3 → E3}
    (hN : essSup (massPerFlux ρ Ψ) volume < ⊤) (x : E3) :
    |loadingFun G ρ Ψ x| ≤ 2 * Real.pi * G * (massPerFlux ρ Ψ x).toReal := by
  unfold loadingFun
  split_ifs with hx
  · have hμ_ne : massPerFlux ρ Ψ x ≠ ⊤ := ne_top_of_le_ne_top hN.ne hx
    have hneg_ne : halfNeg ρ Ψ x ≠ ⊤ :=
      ne_top_of_le_ne_top hμ_ne (by rw [← halfNeg_add_halfPos]; exact le_self_add)
    have hpos_ne : halfPos ρ Ψ x ≠ ⊤ :=
      ne_top_of_le_ne_top hμ_ne (by rw [← halfNeg_add_halfPos]; exact le_add_self)
    have ha : 0 ≤ (halfNeg ρ Ψ x).toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ (halfPos ρ Ψ x).toReal := ENNReal.toReal_nonneg
    have hab : |(halfNeg ρ Ψ x).toReal - (halfPos ρ Ψ x).toReal| ≤
        (halfNeg ρ Ψ x).toReal + (halfPos ρ Ψ x).toReal :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsum : (halfNeg ρ Ψ x).toReal + (halfPos ρ Ψ x).toReal = (massPerFlux ρ Ψ x).toReal := by
      rw [← ENNReal.toReal_add hneg_ne hpos_ne, halfNeg_add_halfPos]
    have hC0 : 0 ≤ 2 * Real.pi * G := by positivity
    rw [abs_mul, abs_of_nonneg hC0, ← hsum]
    exact mul_le_mul_of_nonneg_left hab hC0
  · simp only [abs_zero]
    positivity

private lemma loadingFun_abs_le_essSup {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} {Ψ : ℝ → E3 → E3}
    (hN : essSup (massPerFlux ρ Ψ) volume < ⊤) (x : E3) :
    |loadingFun G ρ Ψ x| ≤ 2 * Real.pi * G * (essSup (massPerFlux ρ Ψ) volume).toReal := by
  unfold loadingFun
  split_ifs with hx
  · have hle := loadingFun_abs_le_toReal hG hN x
    unfold loadingFun at hle
    rw [if_pos hx] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hN.ne hx) (by positivity))
  · simp only [abs_zero]
    positivity

private lemma loadingFun_ofReal_abs_le {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} {Ψ : ℝ → E3 → E3}
    (hN : essSup (massPerFlux ρ Ψ) volume < ⊤) (x : E3) :
    ENNReal.ofReal |loadingFun G ρ Ψ x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x := by
  unfold loadingFun
  split_ifs with hx
  · have hμ_ne : massPerFlux ρ Ψ x ≠ ⊤ := ne_top_of_le_ne_top hN.ne hx
    have hle := loadingFun_abs_le_toReal hG hN x
    unfold loadingFun at hle
    rw [if_pos hx] at hle
    calc ENNReal.ofReal |2 * Real.pi * G * ((halfNeg ρ Ψ x).toReal - (halfPos ρ Ψ x).toReal)|
        ≤ ENNReal.ofReal (2 * Real.pi * G * (massPerFlux ρ Ψ x).toReal) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal (2 * Real.pi * G) * ENNReal.ofReal (massPerFlux ρ Ψ x).toReal :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x := by rw [ENNReal.ofReal_toReal hμ_ne]
  · simp

private lemma setLIntegral_Iio_add (f : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Iio (0 : ℝ), f (s + t) = ∫⁻ u in Iio t, f u := by
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
  have heq : (Iio (0 : ℝ)).indicator (fun s => f (s + t)) = fun s => (Iio t).indicator f (s + t) := by
    ext s
    by_cases hs : s < 0
    · have hs' : s + t < t := by linarith
      simp [hs, hs']
    · have hs' : ¬ s + t < t := by linarith
      simp [hs, hs']
  rw [heq]
  exact lintegral_add_right_eq_self ((Iio t).indicator f) t

private lemma setLIntegral_Ici_add (f : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ici (0 : ℝ), f (s + t) = ∫⁻ u in Ici t, f u := by
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
  have heq : (Ici (0 : ℝ)).indicator (fun s => f (s + t)) = fun s => (Ici t).indicator f (s + t) := by
    ext s
    by_cases hs : 0 ≤ s
    · have hs' : t ≤ s + t := by linarith
      simp [hs, hs']
    · have hs' : ¬ t ≤ s + t := by linarith
      simp [hs, hs']
  rw [heq]
  exact lintegral_add_right_eq_self ((Ici t).indicator f) t

private lemma loadingFun_flow_sub_nonneg {G : ℝ} {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hN : essSup (massPerFlux ρ Ψ) volume < ⊤) {t : ℝ} (ht : 0 ≤ t)
    {x : E3} (hx : massPerFlux ρ Ψ x ≤ essSup (massPerFlux ρ Ψ) volume) :
    loadingFun G ρ Ψ (Ψ t x) - loadingFun G ρ Ψ x = 4 * Real.pi * G * ∫ u in Ico (0 : ℝ) t, ρ (Ψ u x) := by
  obtain ⟨_, hgrp, _, hcont⟩ := flow_props hB hΨ
  have hx' : massPerFlux ρ Ψ (Ψ t x) ≤ essSup (massPerFlux ρ Ψ) volume := by
    rwa [massPerFlux_flow hB hΨ]
  have hμ_ne : massPerFlux ρ Ψ x ≠ ⊤ := ne_top_of_le_ne_top hN.ne hx
  have hneg_t : halfNeg ρ Ψ (Ψ t x) = ∫⁻ u in Iio t, ENNReal.ofReal (ρ (Ψ u x)) := by
    simp only [halfNeg, ← hgrp]
    exact setLIntegral_Iio_add (fun u => ENNReal.ofReal (ρ (Ψ u x))) t
  have hpos_t : halfPos ρ Ψ (Ψ t x) = ∫⁻ u in Ici t, ENNReal.ofReal (ρ (Ψ u x)) := by
    simp only [halfPos, ← hgrp]
    exact setLIntegral_Ici_add (fun u => ENNReal.ofReal (ρ (Ψ u x))) t
  have hIio : Iio t = Iio (0 : ℝ) ∪ Ico (0 : ℝ) t := by
    ext u; simp only [mem_union, mem_Iio, mem_Ico]
    constructor
    · intro h
      by_cases h0 : u < 0
      · exact Or.inl h0
      · exact Or.inr ⟨le_of_not_gt h0, h⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hdisj1 : Disjoint (Iio (0 : ℝ)) (Ico (0 : ℝ) t) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1 h2.1
  have hIci : Ici (0 : ℝ) = Ico (0 : ℝ) t ∪ Ici t := by
    ext u; simp only [mem_union, mem_Ici, mem_Ico]
    constructor
    · intro h
      by_cases hu : u < t
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr (le_of_not_gt hu)
    · rintro (⟨h, _⟩ | h) <;> linarith
  have hdisj2 : Disjoint (Ico (0 : ℝ) t) (Ici t) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2
  let I : ℝ≥0∞ := ∫⁻ u in Ico (0 : ℝ) t, ENNReal.ofReal (ρ (Ψ u x))
  have hneg_eq : halfNeg ρ Ψ (Ψ t x) = halfNeg ρ Ψ x + I := by
    rw [hneg_t, hIio, Measure.restrict_union hdisj1 measurableSet_Ico, lintegral_add_measure]
    rfl
  have hpos_eq : halfPos ρ Ψ x = I + halfPos ρ Ψ (Ψ t x) := by
    rw [halfPos, hIci, Measure.restrict_union hdisj2 measurableSet_Ici, lintegral_add_measure, hpos_t]
  have hneg_ne : halfNeg ρ Ψ x ≠ ⊤ :=
    ne_top_of_le_ne_top hμ_ne (by rw [← halfNeg_add_halfPos]; exact le_self_add)
  have hpos_t_ne : halfPos ρ Ψ (Ψ t x) ≠ ⊤ := by
    have hμt_ne : massPerFlux ρ Ψ (Ψ t x) ≠ ⊤ := ne_top_of_le_ne_top hN.ne hx'
    exact ne_top_of_le_ne_top hμt_ne (by rw [← halfNeg_add_halfPos]; exact le_add_self)
  have hI_ne : I ≠ ⊤ := by
    have hle : I ≤ halfPos ρ Ψ x := by rw [hpos_eq]; exact le_self_add
    exact ne_top_of_le_ne_top hμ_ne (hle.trans (by rw [← halfNeg_add_halfPos]; exact le_add_self))
  have hneg_r : (halfNeg ρ Ψ (Ψ t x)).toReal = (halfNeg ρ Ψ x).toReal + I.toReal := by
    rw [hneg_eq, ENNReal.toReal_add hneg_ne hI_ne]
  have hpos_r : (halfPos ρ Ψ x).toReal = I.toReal + (halfPos ρ Ψ (Ψ t x)).toReal := by
    rw [hpos_eq, ENNReal.toReal_add hI_ne hpos_t_ne]
  have hI_int : ∫ u in Ico (0 : ℝ) t, ρ (Ψ u x) = I.toReal := by
    refine integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u => hρ₀ _) ?_
    exact (hρm.comp (hcont.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  rw [loadingFun, loadingFun, if_pos hx', if_pos hx, hneg_r, hpos_r, hI_int]
  ring

private lemma integral_setIntegral_flow_mul {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    {φ : E3 → ℝ} (hφc : Continuous φ) (hφb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ x‖ ≤ M)
    {s : Set ℝ} (hsf : volume s < ⊤) (c : ℝ) :
    ∫ u in s, ∫ x, ρ (Ψ (u + c) x) * φ x = ∫ x, (∫ u in s, ρ (Ψ (u + c) x)) * φ x := by
  obtain ⟨hmp, _, _, hcont⟩ := flow_props hB hΨ
  obtain ⟨M, _, hM⟩ := hφb
  haveI : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hsf⟩
  let g : ℝ → E3 → ℝ := fun u x => ρ (Ψ (u + c) x) * φ x
  have hg_meas : Measurable (Function.uncurry g) :=
    (hρm.comp (hcont.measurable.comp ((measurable_fst.add measurable_const).prodMk measurable_snd))).mul
      (hφc.measurable.comp measurable_snd)
  have hρ_comp : ∀ u : ℝ, Integrable (fun x => ρ (Ψ (u + c) x)) volume := fun u =>
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hρ).comp_measurePreserving (hmp (u + c)))
  have hg_slice : ∀ u : ℝ, Integrable (g u) volume := fun u => by
    refine ((hρ_comp u).const_mul M).mono'
      ((hρm.comp (flowHomeomorph hB hΨ (u + c)).continuous.measurable).mul hφc.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hρ₀ _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM x) (hρ₀ _)
  have hg_int : Integrable (Function.uncurry g) ((volume.restrict s).prod volume) := by
    rw [integrable_prod_iff hg_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hg_slice, ?_⟩
    have hnorm_meas : AEStronglyMeasurable (fun u => ∫ x, ‖g u x‖) (volume.restrict s) :=
      hg_meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine (integrable_const (M * ∫ x, ρ x)).mono' hnorm_meas (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    calc ∫ x, ‖g u x‖
        ≤ ∫ x, M * ρ (Ψ (u + c) x) := by
          refine integral_mono (hg_slice u).norm ((hρ_comp u).const_mul M) fun x => ?_
          rw [norm_mul, Real.norm_of_nonneg (hρ₀ _), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hM x) (hρ₀ _)
      _ = M * ∫ x, ρ (Ψ (u + c) x) := integral_const_mul M _
      _ = M * ∫ x, ρ x := by
          rw [(hmp (u + c)).integral_comp (flowHomeomorph hB hΨ (u + c)).measurableEmbedding ρ]
  rw [integral_integral_swap hg_int]
  simp_rw [g, integral_mul_const]

private lemma continuous_integral_flow_mul {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    {φ : E3 → ℝ} (hφc : Continuous φ) (hφb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ x‖ ≤ M) :
    Continuous (fun s : ℝ => ∫ x, ρ x * φ (Ψ s x)) := by
  obtain ⟨_, _, _, hcont⟩ := flow_props hB hΨ
  obtain ⟨M, _, hM⟩ := hφb
  refine continuous_of_dominated (bound := fun x => M * ρ x) ?_ ?_ (hρ.const_mul M) ?_
  · intro s
    exact (hρm.mul (hφc.comp (flowHomeomorph hB hΨ s).continuous).measurable).aestronglyMeasurable
  · intro s
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (hρ₀ x), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (hρ₀ x)
  · refine Filter.Eventually.of_forall fun x => ?_
    exact continuous_const.mul (hφc.comp (hcont.comp (continuous_id.prodMk continuous_const)))

private lemma tendsto_inv_mul_setIntegral_Ico_sub {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun t : ℝ => t⁻¹ * ∫ u in Ico (0 : ℝ) t, g (t - u)) (𝓝[>] 0) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp hg.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ⟨ht0, htδ⟩
  haveI : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : IntegrableOn (fun u => g (t - u)) (Ico (0 : ℝ) t) volume :=
    ((hg.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hconst : ∫ u in Ico (0 : ℝ) t, g 0 = t * g 0 := by
    simp [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0.le]
  have hsub : t⁻¹ * (∫ u in Ico (0 : ℝ) t, g (t - u)) - g 0 =
      t⁻¹ * ∫ u in Ico (0 : ℝ) t, (g (t - u) - g 0) := by
    rw [integral_sub hg_int (integrable_const _), hconst, mul_sub, inv_mul_cancel_left₀ ht0.ne']
  rw [Real.dist_eq, hsub, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
  have hle : |∫ u in Ico (0 : ℝ) t, (g (t - u) - g 0)| ≤ ∫ u in Ico (0 : ℝ) t, (ε / 2) := by
    calc |∫ u in Ico (0 : ℝ) t, (g (t - u) - g 0)|
        = ‖∫ u in Ico (0 : ℝ) t, (g (t - u) - g 0)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Ico (0 : ℝ) t, ‖g (t - u) - g 0‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ico (0 : ℝ) t, (ε / 2) := by
          refine setIntegral_mono_on (hg_int.sub (integrable_const _)).norm (integrable_const _) measurableSet_Ico ?_
          intro u ⟨_, hut⟩
          have hdist : dist (t - u) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hut)]
            linarith
          have hlt := hδg hdist
          rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
          exact hlt.le
  have hconst2 : ∫ u in Ico (0 : ℝ) t, (ε / 2) = t * (ε / 2) := by
    simp [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht0.le]
  calc t⁻¹ * |∫ u in Ico (0 : ℝ) t, (g (t - u) - g 0)|
      ≤ t⁻¹ * (t * (ε / 2)) := by
        rw [← hconst2]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le)
    _ = ε / 2 := inv_mul_cancel_left₀ ht0.ne' _
    _ < ε := half_lt_self hε

private lemma loadingFun_isLoading {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρ : Integrable ρ) (hN : essSup (massPerFlux ρ Ψ) volume < ⊤) :
    IsLoading G ρ B (loadingFun G ρ Ψ) := by
  obtain ⟨hmp, hgrp, _, hcont⟩ := flow_props hB hΨ
  set h : E3 → ℝ := loadingFun G ρ Ψ
  set M_h : ℝ := 2 * Real.pi * G * (essSup (massPerFlux ρ Ψ) volume).toReal
  have hMh0 : 0 ≤ M_h := by positivity
  have hh_meas : Measurable h := loadingFun_measurable hB hΨ hρm
  have hh_bound : ∀ x, ‖h x‖ ≤ M_h := fun x => by
    rw [Real.norm_eq_abs]
    exact loadingFun_abs_le_essSup hG hN x
  have hh_memLp : MemLp h ∞ volume :=
    memLp_top_of_bound hh_meas.aestronglyMeasurable M_h (Filter.Eventually.of_forall hh_bound)
  obtain ⟨C_B, hCB⟩ := hB.bounded
  obtain ⟨K_B, hKB⟩ := hB.lipschitz
  have hB_cont : Continuous B := hKB.continuous
  have hhB_memLp : MemLp (fun x => h x • B x) ∞ volume :=
    memLp_top_of_bound (hh_meas.aestronglyMeasurable.smul hB_cont.aestronglyMeasurable) (M_h * max 0 C_B)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul]
        exact mul_le_mul (hh_bound x) ((hCB x).trans (le_max_right _ _)) (norm_nonneg _) hMh0)
  refine ⟨hh_memLp, hhB_memLp.locallyIntegrable le_top, (hρ.const_mul (4 * Real.pi * G)).locallyIntegrable, ?_⟩
  intro φ hφ
  obtain ⟨K_φ, hKφ⟩ := test_lipschitz hφ
  obtain ⟨M_B, hMB0, hMB⟩ := flow_dist_le hB hΨ
  obtain ⟨R₀, hR₀⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : E3)
  set R : ℝ := max 0 R₀
  have hR : tsupport φ ⊆ Metric.closedBall (0 : E3) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  have hφ_cont : Continuous φ := hφ.1.continuous
  have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖φ x‖ ≤ M := exists_bound_of_hasCompactSupport hφ_cont hφ.2
  -- Way 1: limit of F(t) as t → 0+ via dominated convergence
  let F : ℝ → ℝ := fun t => ∫ x, h x * ((φ (Ψ t x) - φ x) / t)
  have hlim1 : Tendsto F (𝓝[>] 0) (𝓝 (∫ x, fderiv ℝ φ x (h x • B x))) := by
    let bound : E3 → ℝ :=
      (Metric.closedBall (0 : E3) (R + M_B)).indicator (fun _ => M_h * ((K_φ : ℝ) * M_B))
    have hbound_int : Integrable bound volume := by
      haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E3) (R + M_B))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : E3) (R + M_B)).measure_lt_top⟩
      exact (integrable_indicator_iff measurableSet_closedBall).mpr (integrable_const _)
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.of_forall fun t => ?_
      exact (hh_meas.mul (((hφ_cont.comp (flowHomeomorph hB hΨ t).continuous).sub hφ_cont).div_const t).measurable).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp only [bound]
      by_cases hx : x ∈ Metric.closedBall (0 : E3) (R + M_B)
      · rw [indicator_of_mem hx, norm_mul, norm_div, Real.norm_of_nonneg ht0.le]
        have hdiff_le : ‖φ (Ψ t x) - φ x‖ ≤ (K_φ : ℝ) * M_B * t := by
          calc ‖φ (Ψ t x) - φ x‖
              = dist (φ (Ψ t x)) (φ x) := (dist_eq_norm _ _).symm
            _ ≤ (K_φ : ℝ) * dist (Ψ t x) x := hKφ.dist_le_mul _ _
            _ = (K_φ : ℝ) * ‖Ψ t x - x‖ := by rw [dist_eq_norm]
            _ ≤ (K_φ : ℝ) * (M_B * |t|) := mul_le_mul_of_nonneg_left (hMB t x) K_φ.coe_nonneg
            _ = (K_φ : ℝ) * M_B * t := by rw [abs_of_pos ht0]; ring
        have hq_le : ‖φ (Ψ t x) - φ x‖ / t ≤ (K_φ : ℝ) * M_B :=
          (div_le_iff₀ ht0).mpr hdiff_le
        exact mul_le_mul (hh_bound x) hq_le (div_nonneg (norm_nonneg _) ht0.le) hMh0
      · rw [indicator_of_notMem hx]
        have hgt : R + M_B < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have hφx : φ x = 0 := by
          by_contra hne
          have hmem : x ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport φ hne)
          simp only [Metric.mem_closedBall, dist_zero_right] at hmem
          linarith
        have hφtx : φ (Ψ t x) = 0 := by
          by_contra hne
          have hmem : Ψ t x ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport φ hne)
          simp only [Metric.mem_closedBall, dist_zero_right] at hmem
          have h1 : ‖x‖ ≤ ‖Ψ t x‖ + ‖Ψ t x - x‖ := by
            calc ‖x‖ = ‖Ψ t x - (Ψ t x - x)‖ := by abel_nf
              _ ≤ ‖Ψ t x‖ + ‖Ψ t x - x‖ := norm_sub_le _ _
          have h2 : ‖Ψ t x - x‖ ≤ M_B := by
            calc ‖Ψ t x - x‖ ≤ M_B * |t| := hMB t x
              _ = M_B * t := by rw [abs_of_pos ht0]
              _ ≤ M_B * 1 := mul_le_mul_of_nonneg_left ht1.le hMB0
              _ = M_B := mul_one _
          linarith
        simp [hφx, hφtx]
    · refine Filter.Eventually.of_forall fun x => ?_
      have hdΨ : HasDerivAt (fun t => Ψ t x) (B x) 0 := by
        simpa [hΨ.zero] using hΨ.deriv 0 x
      have hdφ : HasFDerivAt φ (fderiv ℝ φ x) (Ψ 0 x) := by
        rw [hΨ.zero]
        exact (hφ.1.differentiable (by simp) x).hasFDerivAt
      have hd : HasDerivAt (fun t => φ (Ψ t x)) (fderiv ℝ φ x (B x)) 0 :=
        hdφ.comp_hasDerivAt 0 hdΨ
      have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht => ne_of_gt ht
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
      have hslope' : Tendsto (fun t : ℝ => (φ (Ψ t x) - φ x) / t) (𝓝[>] 0) (𝓝 (fderiv ℝ φ x (B x))) :=
        hslope.congr fun t => by simp [hΨ.zero, smul_eq_mul, inv_mul_eq_div]
      have hmul := hslope'.const_mul (h x)
      simpa only [ContinuousLinearMap.map_smul, smul_eq_mul] using hmul
  -- Way 2: limit of F(t) as t → 0+ via volume preservation and Fubini
  have hlim2 : Tendsto F (𝓝[>] 0) (𝓝 (-∫ x, 4 * Real.pi * G * ρ x * φ x)) := by
    let g : ℝ → ℝ := fun s => ∫ x, ρ x * φ (Ψ s x)
    have hg_cont : Continuous g := continuous_integral_flow_mul hB hΨ hρm hρ₀ hρ hφ_cont hφ_bdd
    have havg : Tendsto (fun t : ℝ => -(4 * Real.pi * G) * (t⁻¹ * ∫ u in Ico (0 : ℝ) t, g (t - u)))
        (𝓝[>] 0) (𝓝 (-(4 * Real.pi * G) * g 0)) :=
      (tendsto_inv_mul_setIntegral_Ico_sub hg_cont).const_mul (-(4 * Real.pi * G))
    have htarget : -(4 * Real.pi * G) * g 0 = -∫ x, 4 * Real.pi * G * ρ x * φ x := by
      simp only [g, hΨ.zero, ← integral_const_mul]
      rw [← integral_neg]
      congr 1; ext x; ring
    rw [htarget] at havg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ.2
    have hφt_int : Integrable (fun x => φ (Ψ t x)) volume :=
      (hφ_cont.comp (flowHomeomorph hB hΨ t).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_flow hB hΨ hφ.2 t)
    have h1_int : Integrable (fun x => h x * φ (Ψ t x)) volume :=
      (hφt_int.norm.const_mul M_h).mono'
        (hh_meas.mul (hφ_cont.comp (flowHomeomorph hB hΨ t).continuous).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hh_bound x) (norm_nonneg _))
    have h2_int : Integrable (fun x => h x * φ x) volume :=
      (hφ_int.norm.const_mul M_h).mono'
        (hh_meas.mul hφ_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hh_bound x) (norm_nonneg _))
    have h1'_int : Integrable (fun x => h (Ψ (-t) x) * φ x) volume :=
      (hφ_int.norm.const_mul M_h).mono'
        ((hh_meas.comp (flowHomeomorph hB hΨ (-t)).continuous.measurable).mul hφ_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hh_bound _) (norm_nonneg _))
    have hF_eq : F t = t⁻¹ * ∫ x, (h (Ψ (-t) x) - h x) * φ x := by
      have hrewrite : (fun x => h x * ((φ (Ψ t x) - φ x) / t)) =
          fun x => t⁻¹ * (h x * φ (Ψ t x) - h x * φ x) := by
        ext x; ring
      have hshift : ∫ x, h x * φ (Ψ t x) = ∫ x, h (Ψ (-t) x) * φ x := by
        rw [← (hmp (-t)).integral_comp (flowHomeomorph hB hΨ (-t)).measurableEmbedding (fun y => h y * φ (Ψ t y))]
        congr 1; ext x
        rw [← hgrp, add_neg_cancel, hΨ.zero]
      simp only [F, hrewrite, integral_const_mul, integral_sub h1_int h2_int, hshift,
        ← integral_sub h1'_int h2_int]
      congr 1; congr 1; ext x; ring
    have hdiff_ae : ∀ᵐ x, (h (Ψ (-t) x) - h x) * φ x =
        -(4 * Real.pi * G) * ((∫ u in Ico (0 : ℝ) t, ρ (Ψ (u + -t) x)) * φ x) := by
      filter_upwards [ae_le_essSup (f := massPerFlux ρ Ψ) (μ := volume)] with x hx
      have hy : massPerFlux ρ Ψ (Ψ (-t) x) ≤ essSup (massPerFlux ρ Ψ) volume := by
        rwa [massPerFlux_flow hB hΨ]
      have hsub := loadingFun_flow_sub_nonneg (G := G) hB hΨ hρm hρ₀ hN ht0.le hy
      have hxt : Ψ t (Ψ (-t) x) = x := by rw [← hgrp, add_neg_cancel, hΨ.zero]
      have hu : (fun u => ρ (Ψ u (Ψ (-t) x))) = fun u => ρ (Ψ (u + -t) x) := by
        ext u; rw [← hgrp]
      rw [hxt, hu] at hsub
      have hsub' : loadingFun G ρ Ψ (Ψ (-t) x) - loadingFun G ρ Ψ x =
          -(4 * Real.pi * G * ∫ u in Ico (0 : ℝ) t, ρ (Ψ (u + -t) x)) := by linarith
      change (loadingFun G ρ Ψ (Ψ (-t) x) - loadingFun G ρ Ψ x) * φ x = _
      rw [hsub']
      ring
    have hvol : volume (Ico (0 : ℝ) t) < ⊤ := by
      rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
    have hfub := integral_setIntegral_flow_mul hB hΨ hρm hρ₀ hρ hφ_cont hφ_bdd hvol (-t)
    have hinner : ∀ u : ℝ, ∫ x, ρ (Ψ (u + -t) x) * φ x = g (t - u) := fun u => by
      rw [← (hmp (t - u)).integral_comp (flowHomeomorph hB hΨ (t - u)).measurableEmbedding
        (fun y => ρ (Ψ (u + -t) y) * φ y)]
      congr 1; ext x
      have h0 : (u + -t) + (t - u) = 0 := by ring
      rw [← hgrp, h0, hΨ.zero]
    rw [hF_eq, integral_congr_ae hdiff_ae, integral_const_mul, ← hfub]
    simp_rw [hinner]
    ring
  exact tendsto_nhds_unique hlim1 hlim2

private lemma eLpNorm_top_eq_essSup {E : Type*} [NormedAddCommGroup E] {f : E3 → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm f ∞ volume = eLpNormEssSup f volume := by
  rw [eLpNorm_exponent_top]
  all_goals exact hf

private lemma eLpNorm_top_le_of_bound {f : E3 → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    eLpNorm f ∞ volume ≤ ENNReal.ofReal C := by
  rw [eLpNorm_top_eq_essSup hf]
  unfold eLpNormEssSup
  refine essSup_le_of_ae_le (ENNReal.ofReal C) (Filter.Eventually.of_forall fun x => ?_)
  calc ‖f x‖ₑ
      = (‖f x‖₊ : ℝ≥0∞) := enorm_eq_nnnorm _
    _ = ENNReal.ofReal (‖f x‖₊ : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ = ENNReal.ofReal |f x| := by rw [coe_nnnorm, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC x)

private lemma lipschitz_ae_differentiableAt {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ᵐ x, DifferentiableAt ℝ f x :=
  hf.ae_differentiableAt

private lemma hasDerivAt_flow_loading_integral
    {G : ℝ} {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    {h : E3 → ℝ} (hh : IsLoading G ρ B h) {φ : E3 → ℝ} (hφ : IsTest φ) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, h (Ψ s x) * φ x) (4 * Real.pi * G * ∫ x, ρ (Ψ t x) * φ x) t := by
  obtain ⟨hmp, hgrp, hlip, hcont⟩ := flow_props hB hΨ
  let φt : E3 → ℝ := fun x => φ (Ψ (-t) x)
  obtain ⟨K_φ, hKφ⟩ := test_lipschitz hφ
  obtain ⟨K_Ψ, hKΨ⟩ := hlip (-t)
  have hKφt : LipschitzWith (K_φ * K_Ψ) φt := hKφ.comp hKΨ
  have hφt_supp : HasCompactSupport φt := hasCompactSupport_comp_flow hB hΨ hφ.2 (-t)
  have hφt_cont : Continuous φt := hKφt.continuous
  have hdiv : ∫ x, fderiv ℝ φt x (h x • B x) = -∫ x, 4 * Real.pi * G * ρ x * φt x :=
    hh.div_eq.lipschitz_test ⟨K_φ * K_Ψ, hKφt⟩ hφt_supp
  have htarget : 4 * Real.pi * G * ∫ x, ρ (Ψ t x) * φ x = ∫ x, -(h x * fderiv ℝ φt x (B x)) := by
    have hshift : ∫ x, ρ (Ψ t x) * φ x = ∫ x, ρ x * φt x := by
      rw [← (hmp t).integral_comp (flowHomeomorph hB hΨ t).measurableEmbedding (fun y => ρ y * φt y)]
      congr 1; ext x
      simp only [φt, ← hgrp, neg_add_cancel, hΨ.zero]
    rw [hshift, ← integral_const_mul]
    have hrhs : ∫ x, 4 * Real.pi * G * (ρ x * φt x) = -∫ x, fderiv ℝ φt x (h x • B x) := by
      have : (fun x => 4 * Real.pi * G * (ρ x * φt x)) = fun x => 4 * Real.pi * G * ρ x * φt x := by
        ext x; ring
      rw [this, hdiv, neg_neg]
    rw [hrhs, ← integral_neg]
    congr 1; ext x
    simp [ContinuousLinearMap.map_smul, smul_eq_mul]
  rw [htarget]
  -- Rewrite m(s) = ∫ h * (φ ∘ Ψ (-s))
  have hm_eq : ∀ s : ℝ, ∫ x, h (Ψ s x) * φ x = ∫ x, h x * φ (Ψ (-s) x) := fun s => by
    rw [← (hmp (-s)).integral_comp (flowHomeomorph hB hΨ (-s)).measurableEmbedding (fun y => h (Ψ s y) * φ y)]
    congr 1; ext x
    rw [← hgrp, add_neg_cancel, hΨ.zero]
  set M_h : ℝ := (eLpNorm h ∞ volume).toReal
  have hMh0 : 0 ≤ M_h := ENNReal.toReal_nonneg
  have htop : eLpNorm h ∞ volume < ⊤ := hh.bounded.eLpNorm_lt_top
  have hh_ae : ∀ᵐ x, ‖h x‖ ≤ M_h := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with x hx
    rw [← eLpNorm_top_eq_essSup hh.bounded.aestronglyMeasurable] at hx
    simpa [enorm_eq_nnnorm, coe_nnnorm] using ENNReal.toReal_mono htop.ne hx
  obtain ⟨M_B, hMB0, hMB⟩ := flow_dist_le hB hΨ
  obtain ⟨R₀, hR₀⟩ := hφt_supp.isCompact.isBounded.subset_closedBall (0 : E3)
  set R : ℝ := max 0 R₀
  have hR : tsupport φt ⊆ Metric.closedBall (0 : E3) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_eq : ∀ᶠ r : ℝ in 𝓝[≠] 0,
      r⁻¹ • ((∫ x, h (Ψ (t + r) x) * φ x) - ∫ x, h (Ψ t x) * φ x) =
      ∫ x, h x * ((φt (Ψ (-r) x) - φt x) / r) := by
    filter_upwards [self_mem_nhdsWithin] with r _
    have hφtr_int : Integrable (fun x => φt (Ψ (-r) x)) volume :=
      (hφt_cont.comp (flowHomeomorph hB hΨ (-r)).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_flow hB hΨ hφt_supp (-r))
    have hφt_int : Integrable φt volume := hφt_cont.integrable_of_hasCompactSupport hφt_supp
    have h1_int : Integrable (fun x => h x * φt (Ψ (-r) x)) volume :=
      (hφtr_int.norm.const_mul M_h).mono'
        (hh.bounded.aestronglyMeasurable.mul
          (hφt_cont.comp (flowHomeomorph hB hΨ (-r)).continuous).aestronglyMeasurable)
        (hh_ae.mono fun x hx => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have h2_int : Integrable (fun x => h x * φt x) volume :=
      (hφt_int.norm.const_mul M_h).mono'
        (hh.bounded.aestronglyMeasurable.mul hφt_cont.aestronglyMeasurable)
        (hh_ae.mono fun x hx => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    have hcomp : (fun x => h x * φ (Ψ (-(t + r)) x)) = fun x => h x * φt (Ψ (-r) x) := by
      ext x
      simp only [φt, ← hgrp, neg_add]
    rw [hm_eq (t + r), hm_eq t, hcomp, smul_eq_mul, ← integral_sub h1_int h2_int, ← integral_const_mul]
    congr 1; ext x; ring
  refine Tendsto.congr' (hslope_eq.mono fun _ h => h.symm) ?_
  let bound : E3 → ℝ :=
    (Metric.closedBall (0 : E3) (R + M_B)).indicator (fun _ => M_h * (((K_φ * K_Ψ : ℝ≥0) : ℝ) * M_B))
  have hbound_int : Integrable bound volume := by
    haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : E3) (R + M_B))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0 : E3) (R + M_B)).measure_lt_top⟩
    exact (integrable_indicator_iff measurableSet_closedBall).mpr (integrable_const _)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Filter.Eventually.of_forall fun r => ?_
    exact hh.bounded.aestronglyMeasurable.mul
      (((hφt_cont.comp (flowHomeomorph hB hΨ (-r)).continuous).sub hφt_cont).div_const r).aestronglyMeasurable
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with r hr_ball hr0
    have hr1 : |r| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hr_ball
    have hrpos : 0 < |r| := abs_pos.mpr hr0
    filter_upwards [hh_ae] with x hx_h
    dsimp only [bound]
    by_cases hx : x ∈ Metric.closedBall (0 : E3) (R + M_B)
    · rw [indicator_of_mem hx, norm_mul, norm_div, Real.norm_eq_abs]
      have hdiff_le : ‖φt (Ψ (-r) x) - φt x‖ ≤ ((K_φ * K_Ψ : ℝ≥0) : ℝ) * M_B * |r| := by
        calc ‖φt (Ψ (-r) x) - φt x‖
            = dist (φt (Ψ (-r) x)) (φt x) := (dist_eq_norm _ _).symm
          _ ≤ ((K_φ * K_Ψ : ℝ≥0) : ℝ) * dist (Ψ (-r) x) x := hKφt.dist_le_mul _ _
          _ = ((K_φ * K_Ψ : ℝ≥0) : ℝ) * ‖Ψ (-r) x - x‖ := by rw [dist_eq_norm]
          _ ≤ ((K_φ * K_Ψ : ℝ≥0) : ℝ) * (M_B * |-r|) :=
              mul_le_mul_of_nonneg_left (hMB (-r) x) (K_φ * K_Ψ).coe_nonneg
          _ = ((K_φ * K_Ψ : ℝ≥0) : ℝ) * M_B * |r| := by rw [abs_neg]; ring
      have hq_le : ‖φt (Ψ (-r) x) - φt x‖ / |r| ≤ ((K_φ * K_Ψ : ℝ≥0) : ℝ) * M_B :=
        (div_le_iff₀ hrpos).mpr hdiff_le
      exact mul_le_mul hx_h hq_le (div_nonneg (norm_nonneg _) hrpos.le) hMh0
    · rw [indicator_of_notMem hx]
      have hgt : R + M_B < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hφx : φt x = 0 := by
        by_contra hne
        have hmem : x ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport φt hne)
        simp only [Metric.mem_closedBall, dist_zero_right] at hmem
        linarith
      have hφrx : φt (Ψ (-r) x) = 0 := by
        by_contra hne
        have hmem : Ψ (-r) x ∈ Metric.closedBall (0 : E3) R := hR (subset_tsupport φt hne)
        simp only [Metric.mem_closedBall, dist_zero_right] at hmem
        have h1 : ‖x‖ ≤ ‖Ψ (-r) x‖ + ‖Ψ (-r) x - x‖ := by
          calc ‖x‖ = ‖Ψ (-r) x - (Ψ (-r) x - x)‖ := by abel_nf
            _ ≤ ‖Ψ (-r) x‖ + ‖Ψ (-r) x - x‖ := norm_sub_le _ _
        have h2 : ‖Ψ (-r) x - x‖ ≤ M_B := by
          calc ‖Ψ (-r) x - x‖ ≤ M_B * |-r| := hMB (-r) x
            _ = M_B * |r| := by rw [abs_neg]
            _ ≤ M_B * 1 := mul_le_mul_of_nonneg_left hr1.le hMB0
            _ = M_B := mul_one _
        linarith
      simp [hφx, hφrx]
  · filter_upwards [lipschitz_ae_differentiableAt hKφt] with x hdx
    have hdΨ : HasDerivAt (fun s : ℝ => Ψ s x) (B x) 0 := by
      simpa [hΨ.zero] using hΨ.deriv 0 x
    have hdφ : HasFDerivAt φt (fderiv ℝ φt x) (Ψ 0 x) := by
      rw [hΨ.zero]
      exact hdx.hasFDerivAt
    have hd0 : HasDerivAt (fun s : ℝ => φt (Ψ s x)) (fderiv ℝ φt x (B x)) 0 := by
      have h := hdφ.comp_hasDerivAt 0 hdΨ
      exact h
    have hd0' : HasDerivAt (fun s : ℝ => φt (Ψ s x)) (fderiv ℝ φt x (B x)) (-0) := by
      rw [neg_zero]; exact hd0
    have hd : HasDerivAt (fun r : ℝ => φt (Ψ (-r) x)) (-fderiv ℝ φt x (B x)) 0 := by
      have h := hd0'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      rw [mul_neg_one] at h
      exact h
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hslope' : Tendsto (fun r : ℝ => (φt (Ψ (-r) x) - φt x) / r) (𝓝[≠] 0) (𝓝 (-fderiv ℝ φt x (B x))) :=
      hslope.congr fun r => by simp [hΨ.zero, smul_eq_mul, inv_mul_eq_div]
    have hmul := hslope'.const_mul (h x)
    rwa [mul_neg] at hmul

private lemma lintegral_setLIntegral_flow_lt_top {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ : Integrable ρ)
    {s : Set ℝ} (hsf : volume s < ⊤) :
    ∫⁻ x, ∫⁻ u in s, ENNReal.ofReal (ρ (Ψ u x)) < ⊤ := by
  obtain ⟨hmp, _, _, hcont⟩ := flow_props hB hΨ
  haveI : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hsf⟩
  let f : E3 × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (ρ (Ψ p.2 p.1))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hρm.comp (hcont.comp continuous_swap).measurable)
  change ∫⁻ x, ∫⁻ u in s, f (x, u) < ⊤
  rw [lintegral_lintegral_swap hf.aemeasurable]
  have hslice : ∀ u : ℝ, ∫⁻ x, ENNReal.ofReal (ρ (Ψ u x)) = ∫⁻ x, ENNReal.ofReal (ρ x) := fun u => by
    change ∫⁻ x, (ENNReal.ofReal ∘ ρ) (Ψ u x) = ∫⁻ x, (ENNReal.ofReal ∘ ρ) x
    rw [← lintegral_map (ENNReal.measurable_ofReal.comp hρm) (hmp u).measurable, (hmp u).map_eq]
  simp_rw [f, hslice]
  rw [lintegral_const, Measure.restrict_apply_univ]
  have hρ_lt : ∫⁻ x, ENNReal.ofReal (ρ x) < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (ρ x)
        ≤ ∫⁻ x, ‖ρ x‖ₑ := lintegral_mono fun x => by
          calc ENNReal.ofReal (ρ x)
              ≤ ENNReal.ofReal ‖ρ x‖ := ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (Real.norm_eq_abs _).ge)
            _ = ENNReal.ofReal (‖ρ x‖₊ : ℝ) := by rw [coe_nnnorm]
            _ = (‖ρ x‖₊ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
            _ = ‖ρ x‖ₑ := (enorm_eq_nnnorm _).symm
      _ < ⊤ := hρ.2
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hρ_lt.ne hsf.ne)

private lemma integrable_setIntegral_flow {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    {s : Set ℝ} (hsf : volume s < ⊤) :
    Integrable (fun x => ∫ u in s, ρ (Ψ u x)) volume := by
  obtain ⟨_, _, _, hcont⟩ := flow_props hB hΨ
  have hmeas : AEStronglyMeasurable (fun x => ∫ u in s, ρ (Ψ u x)) volume :=
    (hρm.comp (hcont.comp continuous_swap).measurable).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  calc ∫⁻ x, ‖∫ u in s, ρ (Ψ u x)‖ₑ
      ≤ ∫⁻ x, ∫⁻ u in s, ENNReal.ofReal (ρ (Ψ u x)) := by
        refine lintegral_mono fun x => ?_
        have hnn : 0 ≤ ∫ u in s, ρ (Ψ u x) := integral_nonneg fun u => hρ₀ _
        have hint : ∫ u in s, ρ (Ψ u x) = (∫⁻ u in s, ENNReal.ofReal (ρ (Ψ u x))).toReal :=
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u => hρ₀ _)
            (hρm.comp (hcont.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        calc ‖∫ u in s, ρ (Ψ u x)‖ₑ
            = (‖∫ u in s, ρ (Ψ u x)‖₊ : ℝ≥0∞) := enorm_eq_nnnorm _
          _ = ENNReal.ofReal (‖∫ u in s, ρ (Ψ u x)‖₊ : ℝ) := ENNReal.ofReal_coe_nnreal.symm
          _ = ENNReal.ofReal (∫ u in s, ρ (Ψ u x)) := by rw [coe_nnnorm, Real.norm_of_nonneg hnn]
          _ = ENNReal.ofReal (∫⁻ u in s, ENNReal.ofReal (ρ (Ψ u x))).toReal := by rw [hint]
          _ ≤ ∫⁻ u in s, ENNReal.ofReal (ρ (Ψ u x)) := ENNReal.ofReal_toReal_le
    _ < ⊤ := lintegral_setLIntegral_flow_lt_top hB hΨ hρm hρ hsf

private lemma loading_lower_bound_measurable {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρm : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρ : Integrable ρ) {h : E3 → ℝ} (hh : IsLoading G ρ B h) :
    ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume ≤ eLpNorm h ∞ volume := by
  obtain ⟨hmp, hgrp, _, hcont⟩ := flow_props hB hΨ
  set M : ℝ := (eLpNorm h ∞ volume).toReal
  have htop : eLpNorm h ∞ volume < ⊤ := hh.bounded.eLpNorm_lt_top
  have hh_ae : ∀ᵐ y, |h y| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with y hy
    rw [← eLpNorm_top_eq_essSup hh.bounded.aestronglyMeasurable] at hy
    simpa [enorm_eq_nnnorm, coe_nnnorm, Real.norm_eq_abs] using ENNReal.toReal_mono htop.ne hy
  have hstep : ∀ n : ℕ, ∀ᵐ x,
      ENNReal.ofReal (2 * Real.pi * G) * ∫⁻ u in Ioc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (ρ (Ψ u x)) ≤
      eLpNorm h ∞ volume := by
    intro n
    set a : ℝ := -(n : ℝ)
    set b : ℝ := (n : ℝ)
    have hab : a ≤ b := by
      simp only [a, b]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hvol : volume (Ioc a b) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have hf_loc : LocallyIntegrable (fun x => h (Ψ b x) - h (Ψ a x)) volume :=
      ((hh.bounded.comp_measurePreserving (hmp b)).sub
        (hh.bounded.comp_measurePreserving (hmp a))).locallyIntegrable le_top
    have hg_loc : LocallyIntegrable (fun x => 4 * Real.pi * G * ∫ u in Ioc a b, ρ (Ψ u x)) volume :=
      ((integrable_setIntegral_flow hB hΨ hρm hρ₀ hρ hvol).const_mul (4 * Real.pi * G)).locallyIntegrable
    have hae_eq : (fun x => h (Ψ b x) - h (Ψ a x)) =ᵐ[volume]
        (fun x => 4 * Real.pi * G * ∫ u in Ioc a b, ρ (Ψ u x)) := by
      refine ae_eq_of_integral_contDiff_smul_eq hf_loc hg_loc ?_
      intro φ hφ1 hφ2
      have hφ : IsTest φ := ⟨hφ1, hφ2⟩
      have hφ_cont : Continuous φ := hφ1.continuous
      have hφ_bdd : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ x, ‖φ x‖ ≤ Mφ :=
        exists_bound_of_hasCompactSupport hφ_cont hφ2
      have hg_cont : Continuous (fun s : ℝ => 4 * Real.pi * G * ∫ x, ρ (Ψ s x) * φ x) := by
        refine continuous_const.mul ?_
        have hrew : (fun s : ℝ => ∫ x, ρ (Ψ s x) * φ x) = fun s : ℝ => ∫ x, ρ x * φ (Ψ (-s) x) := by
          ext s
          rw [← (hmp (-s)).integral_comp (flowHomeomorph hB hΨ (-s)).measurableEmbedding
            (fun y => ρ (Ψ s y) * φ y)]
          congr 1; ext x
          rw [← hgrp, add_neg_cancel, hΨ.zero]
        rw [hrew]
        exact (continuous_integral_flow_mul hB hΨ hρm hρ₀ hρ hφ_cont hφ_bdd).comp continuous_neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_flow_loading_integral hB hΨ hρm hρ₀ hρ hh hφ s)
        (hg_cont.intervalIntegrable a b)
      rw [intervalIntegral.integral_of_le hab, integral_const_mul] at hftc
      have hfub := integral_setIntegral_flow_mul hB hΨ hρm hρ₀ hρ hφ_cont hφ_bdd hvol 0
      simp only [add_zero] at hfub
      have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ2
      have hb_int : Integrable (fun x => h (Ψ b x) * φ x) volume :=
        (hφ_int.norm.const_mul M).mono'
          ((hh.bounded.comp_measurePreserving (hmp b)).aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
          (((hmp b).quasiMeasurePreserving.ae hh_ae).mono fun x hx => by
            rw [norm_mul, Real.norm_eq_abs (h (Ψ b x))]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      have ha_int : Integrable (fun x => h (Ψ a x) * φ x) volume :=
        (hφ_int.norm.const_mul M).mono'
          ((hh.bounded.comp_measurePreserving (hmp a)).aestronglyMeasurable.mul hφ_cont.aestronglyMeasurable)
          (((hmp a).quasiMeasurePreserving.ae hh_ae).mono fun x hx => by
            rw [norm_mul, Real.norm_eq_abs (h (Ψ a x))]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      calc ∫ x, φ x • (h (Ψ b x) - h (Ψ a x))
          = ∫ x, (h (Ψ b x) * φ x - h (Ψ a x) * φ x) := by
            congr 1; ext x; rw [smul_eq_mul]; ring
        _ = (∫ x, h (Ψ b x) * φ x) - ∫ x, h (Ψ a x) * φ x := integral_sub hb_int ha_int
        _ = 4 * Real.pi * G * ∫ u in Ioc a b, ∫ x, ρ (Ψ u x) * φ x := hftc.symm
        _ = 4 * Real.pi * G * ∫ x, (∫ u in Ioc a b, ρ (Ψ u x)) * φ x := by rw [hfub]
        _ = ∫ x, φ x • (4 * Real.pi * G * ∫ u in Ioc a b, ρ (Ψ u x)) := by
            rw [← integral_const_mul]
            congr 1; ext x; rw [smul_eq_mul]; ring
    have hf_meas : Measurable (fun x => ∫⁻ u in Ioc a b, ENNReal.ofReal (ρ (Ψ u x))) :=
      (ENNReal.measurable_ofReal.comp (hρm.comp (hcont.comp continuous_swap).measurable)).lintegral_prod_right'
    have hfin : ∀ᵐ x, ∫⁻ u in Ioc a b, ENNReal.ofReal (ρ (Ψ u x)) < ⊤ :=
      ae_lt_top hf_meas (lintegral_setLIntegral_flow_lt_top hB hΨ hρm hρ hvol).ne
    filter_upwards [hae_eq, (hmp b).quasiMeasurePreserving.ae hh_ae,
      (hmp a).quasiMeasurePreserving.ae hh_ae, hfin] with x hxeq hxb hxa hxf
    have hbound : 2 * Real.pi * G * ∫ u in Ioc a b, ρ (Ψ u x) ≤ M := by
      have h1 : h (Ψ b x) ≤ M := (le_abs_self _).trans hxb
      have h2 : -h (Ψ a x) ≤ M := (neg_le_abs _).trans hxa
      have h4 : 4 * Real.pi * G * ∫ u in Ioc a b, ρ (Ψ u x) =
          2 * (2 * Real.pi * G * ∫ u in Ioc a b, ρ (Ψ u x)) := by ring
      linarith
    have hint : ∫ u in Ioc a b, ρ (Ψ u x) = (∫⁻ u in Ioc a b, ENNReal.ofReal (ρ (Ψ u x))).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u => hρ₀ _)
        (hρm.comp (hcont.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    calc ENNReal.ofReal (2 * Real.pi * G) * ∫⁻ u in Ioc a b, ENNReal.ofReal (ρ (Ψ u x))
        = ENNReal.ofReal (2 * Real.pi * G) * ENNReal.ofReal (∫ u in Ioc a b, ρ (Ψ u x)) := by
          rw [hint, ENNReal.ofReal_toReal hxf.ne]
      _ = ENNReal.ofReal (2 * Real.pi * G * ∫ u in Ioc a b, ρ (Ψ u x)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hbound
      _ = eLpNorm h ∞ volume := ENNReal.ofReal_toReal htop.ne
  have hae_all : ∀ᵐ x, ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x ≤ eLpNorm h ∞ volume := by
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n =>
      (Ioc (-(n : ℝ)) (n : ℝ)).indicator (fun u => ENNReal.ofReal (ρ (Ψ u x)))
    have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
      (ENNReal.measurable_ofReal.comp
        (hρm.comp (hcont.measurable.comp (measurable_id.prodMk measurable_const)))).indicator measurableSet_Ioc
    have hfn_mono : Monotone fn := by
      intro m n hmn u
      by_cases hu : u ∈ Ioc (-(m : ℝ)) (m : ℝ)
      · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        have hu' : u ∈ Ioc (-(n : ℝ)) (n : ℝ) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        simp [fn, hu, hu']
      · simp [fn, hu]
    have hsup : (fun u => ENNReal.ofReal (ρ (Ψ u x))) = fun u => ⨆ n : ℕ, fn n u := by
      ext u
      refine le_antisymm ?_ (iSup_le fun n => by
        by_cases hu : u ∈ Ioc (-(n : ℝ)) (n : ℝ) <;> simp [fn, hu])
      obtain ⟨n, hn⟩ := exists_nat_gt |u|
      have hu : u ∈ Ioc (-(n : ℝ)) (n : ℝ) := by
        rw [abs_lt] at hn
        exact ⟨hn.1, hn.2.le⟩
      exact le_iSup_of_le n (by simp [fn, hu])
    have hμ_eq : massPerFlux ρ Ψ x = ⨆ n : ℕ, ∫⁻ u in Ioc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (ρ (Ψ u x)) := by
      calc massPerFlux ρ Ψ x
          = ∫⁻ u, ⨆ n : ℕ, fn n u := by
            unfold massPerFlux
            rw [hsup]
        _ = ⨆ n : ℕ, ∫⁻ u, fn n u := lintegral_iSup hfn_meas hfn_mono
        _ = ⨆ n : ℕ, ∫⁻ u in Ioc (-(n : ℝ)) (n : ℝ), ENNReal.ofReal (ρ (Ψ u x)) := by
            congr 1; ext n
            exact lintegral_indicator measurableSet_Ioc (fun u => ENNReal.ofReal (ρ (Ψ u x)))
    rw [hμ_eq, ENNReal.mul_iSup]
    exact iSup_le hx
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi * G)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : essSup (massPerFlux ρ Ψ) volume ≤ eLpNorm h ∞ volume / c := by
    refine essSup_le_of_ae_le (eLpNorm h ∞ volume / c) ?_
    filter_upwards [hae_all] with x hx
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop), mul_comm]
    exact hx
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hctop)).mp hdiv

theorem prove_lemma_loading {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) :
    ((∃ h, IsLoading G ρ B h) ↔ essSup (massPerFlux ρ Ψ) volume < ⊤) ∧
    (∀ h, IsLoading G ρ B h → ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume ≤ eLpNorm h ∞ volume) ∧
    (essSup (massPerFlux ρ Ψ) volume < ⊤ → ∃ h, IsLoading G ρ B h ∧
      eLpNorm h ∞ volume = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume ∧
      (∀ᵐ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x) ∧
      (Measurable ρ → ∀ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x)) := by
  let ρ' : E3 → ℝ := fun x => max 0 (hρ.1.mk ρ x)
  have hρ'm : Measurable ρ' := measurable_const.max hρ.1.stronglyMeasurable_mk.measurable
  have hρ'₀ : ∀ x, 0 ≤ ρ' x := fun x => le_max_left _ _
  have hρ'_ae : ρ' =ᵐ[volume] ρ := by
    filter_upwards [hρ.1.ae_eq_mk] with x hx
    simp only [ρ', ← hx, max_eq_right (hρ₀ x)]
  have hρ'_int : Integrable ρ' := hρ.congr hρ'_ae.symm
  have hμ_ae : massPerFlux ρ' Ψ =ᵐ[volume] massPerFlux ρ Ψ := massPerFlux_congr_ae hB hΨ hρ'_ae
  have hN_eq : essSup (massPerFlux ρ' Ψ) volume = essSup (massPerFlux ρ Ψ) volume := essSup_congr_ae hμ_ae
  have hlower : ∀ h, IsLoading G ρ B h →
      ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume ≤ eLpNorm h ∞ volume := by
    intro h hh
    rw [← hN_eq]
    exact loading_lower_bound_measurable hG hB hΨ hρ'm hρ'₀ hρ'_int (isLoading_congr_ae hρ'_ae.symm hh)
  have hexists : essSup (massPerFlux ρ Ψ) volume < ⊤ → ∃ h, IsLoading G ρ B h ∧
      eLpNorm h ∞ volume = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume ∧
      (∀ᵐ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x) ∧
      (Measurable ρ → ∀ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x) := by
    intro hN
    by_cases hρm : Measurable ρ
    · set h := loadingFun G ρ Ψ
      have hh : IsLoading G ρ B h := loadingFun_isLoading hG hB hΨ hρm hρ₀ hρ hN
      have hle : eLpNorm h ∞ volume ≤ ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume := by
        calc eLpNorm h ∞ volume
            ≤ ENNReal.ofReal (2 * Real.pi * G * (essSup (massPerFlux ρ Ψ) volume).toReal) :=
              eLpNorm_top_le_of_bound hh.bounded.aestronglyMeasurable (loadingFun_abs_le_essSup hG hN)
          _ = ENNReal.ofReal (2 * Real.pi * G) * ENNReal.ofReal (essSup (massPerFlux ρ Ψ) volume).toReal :=
              ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume := by
              rw [ENNReal.ofReal_toReal hN.ne]
      have heq : eLpNorm h ∞ volume = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume :=
        le_antisymm hle (hlower h hh)
      have hpt : ∀ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x :=
        loadingFun_ofReal_abs_le hG hN
      exact ⟨h, hh, heq, Filter.Eventually.of_forall hpt, fun _ => hpt⟩
    · have hN' : essSup (massPerFlux ρ' Ψ) volume < ⊤ := by rwa [hN_eq]
      set h := loadingFun G ρ' Ψ
      have hh' : IsLoading G ρ' B h := loadingFun_isLoading hG hB hΨ hρ'm hρ'₀ hρ'_int hN'
      have hh : IsLoading G ρ B h := isLoading_congr_ae hρ'_ae hh'
      have hle : eLpNorm h ∞ volume ≤ ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume := by
        rw [← hN_eq]
        calc eLpNorm h ∞ volume
            ≤ ENNReal.ofReal (2 * Real.pi * G * (essSup (massPerFlux ρ' Ψ) volume).toReal) :=
              eLpNorm_top_le_of_bound hh.bounded.aestronglyMeasurable (loadingFun_abs_le_essSup hG hN')
          _ = ENNReal.ofReal (2 * Real.pi * G) * ENNReal.ofReal (essSup (massPerFlux ρ' Ψ) volume).toReal :=
              ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ' Ψ) volume := by
              rw [ENNReal.ofReal_toReal hN'.ne]
      have heq : eLpNorm h ∞ volume = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume :=
        le_antisymm hle (hlower h hh)
      have hae : ∀ᵐ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x := by
        filter_upwards [hμ_ae] with x hx
        rw [← hx]
        exact loadingFun_ofReal_abs_le hG hN' x
      exact ⟨h, hh, heq, hae, fun hm => absurd hm hρm⟩
  refine ⟨⟨?_, fun hN => ?_⟩, hlower, hexists⟩
  · rintro ⟨h, hh⟩
    have hle := hlower h hh
    have hlt : eLpNorm h ∞ volume < ⊤ := hh.bounded.eLpNorm_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hle
    exact not_le_of_gt hlt hle
  · obtain ⟨h, hh, _⟩ := hexists hN
    exact ⟨h, hh⟩

end MagneticThreshold

end
