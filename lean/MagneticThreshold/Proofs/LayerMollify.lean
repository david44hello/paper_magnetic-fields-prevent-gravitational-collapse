/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
Changed for this library: the namespace `Mollify` below (sections 1 to 4) is adapted from the file `Mollify.lean` of the project SteklovLean,
Copyright (c) 2026 Igor Kozyrev, released under the Apache License 2.0.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Mollification and weak gradients -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function ContinuousLinearMap
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Convolution

noncomputable section

namespace MagneticThreshold

namespace Mollify

section Core

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSub₂ G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant]

omit [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [μ.IsAddLeftInvariant]
  [μ.IsAddRightInvariant] in
/-- Pointwise Cauchy–Schwarz against a probability density.  Needs no invariance of `μ` at all —
the translation only appears inside `Ψ`. -/
theorem lconv_sq_le_pointwise {Φ Ψ : G → ℝ≥0∞} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦ1 : ∫⁻ t, Φ t ∂μ = 1) (x : G) :
    (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ) ≤ ∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ := by
  have hsq : ∀ a : ℝ≥0∞, (a ^ ((2:ℝ)⁻¹)) ^ (2:ℝ) = a := by
    intro a; rw [← ENNReal.rpow_mul]; norm_num
  have hf : Measurable fun t : G => Φ t ^ ((2:ℝ)⁻¹) := hΦ.pow_const _
  have hg : Measurable fun t : G => Φ t ^ ((2:ℝ)⁻¹) * Ψ (x - t) :=
    (hΦ.pow_const _).mul (hΨ.comp (measurable_const.sub measurable_id))
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  simp only [Pi.mul_apply] at H
  have e1 : ∀ t : G, Φ t ^ ((2:ℝ)⁻¹) * (Φ t ^ ((2:ℝ)⁻¹) * Ψ (x - t)) = Φ t * Ψ (x - t) := by
    intro t
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e3 : ∀ t : G, (Φ t ^ ((2:ℝ)⁻¹) * Ψ (x - t)) ^ (2:ℝ) = Φ t * Ψ (x - t) ^ (2:ℝ) := by
    intro t; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq]
  simp only [e1, fun t => hsq (Φ t), e3] at H
  rw [hΦ1] at H
  simp only [ENNReal.one_rpow, one_mul] at H
  calc (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ)
      ≤ ((∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ))) ^ (2:ℝ) :=
        ENNReal.rpow_le_rpow H (by norm_num)
    _ = ∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ := by rw [← ENNReal.rpow_mul]; norm_num

omit [μ.IsAddLeftInvariant] in
/-- **Young's inequality `‖Φ ⋆ Ψ‖₂ ≤ ‖Ψ‖₂` for a probability density `Φ`**, `ℝ≥0∞` form. -/
theorem lintegral_lconv_rpow_two_le {Φ Ψ : G → ℝ≥0∞} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦ1 : ∫⁻ t, Φ t ∂μ = 1) :
    ∫⁻ x, (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ) ∂μ ≤ ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ := by
  have hmeas : Measurable (uncurry fun (x t : G) => Φ t * Ψ (x - t) ^ (2:ℝ)) :=
    (hΦ.comp measurable_snd).mul ((hΨ.comp (measurable_fst.sub measurable_snd)).pow_const _)
  calc ∫⁻ x, (∫⁻ t, Φ t * Ψ (x - t) ∂μ) ^ (2:ℝ) ∂μ
      ≤ ∫⁻ x, ∫⁻ t, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ ∂μ :=
        lintegral_mono fun x => lconv_sq_le_pointwise hΦ hΨ hΦ1 x
    _ = ∫⁻ t, ∫⁻ x, Φ t * Ψ (x - t) ^ (2:ℝ) ∂μ ∂μ := lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t, Φ t * ∫⁻ x, Ψ (x - t) ^ (2:ℝ) ∂μ ∂μ :=
        lintegral_congr fun t =>
          lintegral_const_mul'' _ ((hΨ.comp (measurable_id.sub_const t)).pow_const _).aemeasurable
    _ = ∫⁻ t, Φ t * ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ ∂μ :=
        lintegral_congr fun t => by rw [lintegral_sub_right_eq_self (fun x => Ψ x ^ (2:ℝ)) t]
    _ = (∫⁻ t, Φ t ∂μ) * ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ := lintegral_mul_const'' _ hΦ.aemeasurable
    _ = ∫⁻ x, Ψ x ^ (2:ℝ) ∂μ := by rw [hΦ1, one_mul]

end Core

/-! ## 2.  Young's inequality in `eLpNorm` form for the Bochner convolution -/

section Bridge

variable {G : Type*} [MeasurableSpace G] [NormedAddCommGroup G] [BorelSpace G]
  [SecondCountableTopology G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

omit [CompleteSpace E'] in
/-- **Young's inequality** `‖φ ⋆ g‖₂ ≤ ‖g‖₂` for a nonnegative `φ` with `∫ φ = 1`. -/
theorem eLpNorm_convolution_two_le
    {φ : G → ℝ} (hφm : Measurable φ) (hφ0 : ∀ t, 0 ≤ φ t) (hφi : Integrable φ μ)
    (hφ1 : ∫ t, φ t ∂μ = 1) {g : G → E'} (hg : AEStronglyMeasurable g μ) :
    eLpNorm (φ ⋆[lsmul ℝ ℝ, μ] g) 2 μ ≤ eLpNorm g 2 μ := by
  set Φ : G → ℝ≥0∞ := fun t => ENNReal.ofReal (φ t) with hΦdef
  have hΦm : Measurable Φ := ENNReal.measurable_ofReal.comp hφm
  have hΦ1 : ∫⁻ t, Φ t ∂μ = 1 := by
    rw [hΦdef, ← ofReal_integral_eq_lintegral_ofReal hφi (Filter.Eventually.of_forall hφ0), hφ1]
    simp
  have hΨae : AEMeasurable (fun x => ‖g x‖ₑ) μ := hg.enorm
  set Ψ' : G → ℝ≥0∞ := hΨae.mk _ with hΨ'def
  have hΨ'm : Measurable Ψ' := hΨae.measurable_mk
  have hΨΨ' : (fun x => ‖g x‖ₑ) =ᵐ[μ] Ψ' := hΨae.ae_eq_mk
  have hpt : ∀ x : G, ‖(φ ⋆[lsmul ℝ ℝ, μ] g) x‖ₑ ≤ ∫⁻ t, Φ t * Ψ' (x - t) ∂μ := by
    intro x
    have h1 : ‖(φ ⋆[lsmul ℝ ℝ, μ] g) x‖ₑ ≤ ∫⁻ t, ‖φ t • g (x - t)‖ₑ ∂μ := by
      rw [convolution_def]
      simpa using enorm_integral_le_lintegral_enorm (fun t => (lsmul ℝ ℝ (φ t)) (g (x - t)))
    refine h1.trans (le_of_eq ?_)
    have hmp := (Measure.measurePreserving_sub_left μ x)
    have hae : (fun t => ‖g (x - t)‖ₑ) =ᵐ[μ] fun t => Ψ' (x - t) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hΨΨ'
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [enorm_smul, Real.enorm_eq_ofReal (hφ0 t), ht]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)
      (hφm.aestronglyMeasurable.convolution (lsmul ℝ ℝ) hg),
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg, eLpNorm', eLpNorm']
  have htr : (2:ℝ≥0∞).toReal = (2:ℝ) := by norm_num
  rw [htr]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  calc ∫⁻ x, ‖(φ ⋆[lsmul ℝ ℝ, μ] g) x‖ₑ ^ (2:ℝ) ∂μ
      ≤ ∫⁻ x, (∫⁻ t, Φ t * Ψ' (x - t) ∂μ) ^ (2:ℝ) ∂μ :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) (by norm_num)
    _ ≤ ∫⁻ x, Ψ' x ^ (2:ℝ) ∂μ := lintegral_lconv_rpow_two_le hΦm hΨ'm hΦ1
    _ = ∫⁻ x, ‖g x‖ₑ ^ (2:ℝ) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hΨΨ'] with x hx
        rw [hx]

end Bridge

/-! ## 3.  Mollification of continuous compactly supported functions -/

section Bump

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- Mollification converges **uniformly** for a uniformly continuous function.  This is exactly
what `ContDiffBump.dist_normed_convolution_le` gives once one notices that the bound it
produces does not depend on the base point. -/
theorem unif_bump_conv {g : G → E'} (hg : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : G), φ.rOut ≤ δ →
      ∀ x, dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x) (g x) ≤ ε := by
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  refine ⟨δ, hδ, fun φ hφ x => ?_⟩
  refine ContDiffBump.dist_normed_convolution_le hg.continuous.aestronglyMeasurable ?_
  intro y hy
  rw [mem_ball] at hy
  exact (hδg (lt_of_lt_of_le hy hφ)).le

omit [CompleteSpace E'] in
theorem supp_bump_conv_subset {h : G → E'} {R : ℝ} (hR : tsupport h ⊆ closedBall 0 R)
    (φ : ContDiffBump (0 : G)) (hφ : φ.rOut ≤ 1) :
    support (φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) ⊆ closedBall (0:G) (R + 1) := by
  refine (support_convolution_subset _).trans ?_
  rw [φ.support_normed_eq]
  rintro y ⟨a, ha, b, hb, rfl⟩
  have h1 : ‖a‖ < φ.rOut := by simpa [mem_ball, dist_zero_right] using ha
  have h2 : ‖b‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using hR (subset_tsupport _ hb)
  simp only [mem_closedBall, dist_zero_right]
  calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
    _ ≤ 1 + R := add_le_add (h1.le.trans hφ) h2
    _ = R + 1 := add_comm _ _

/-- `L²` estimate for the mollification of a continuous compactly supported function. -/
theorem eLpNorm_bump_conv_sub_le {h : G → E'} (hcont : Continuous h) (hcs : HasCompactSupport h)
    {R : ℝ} (hR : tsupport h ⊆ closedBall 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ φ : ContDiffBump (0 : G), φ.rOut ≤ δ →
      eLpNorm ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ
        ≤ ENNReal.ofReal ε * μ (closedBall (0:G) (R + 1)) ^ (1 / (2:ℝ≥0∞).toReal) := by
  have hunif : UniformContinuous h := hcs.uniformContinuous_of_continuous hcont
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun φ hφ => ?_⟩
  have hφ1 : φ.rOut ≤ 1 := hφ.trans (min_le_right _ _)
  have hφδ : φ.rOut ≤ δ := hφ.trans (min_le_left _ _)
  have hdist : ∀ x, dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] h) x) (h x) ≤ ε := by
    intro x
    refine ContDiffBump.dist_normed_convolution_le hcont.aestronglyMeasurable ?_
    intro y hy
    rw [mem_ball] at hy
    exact (hδg (lt_of_lt_of_le hy hφδ)).le
  refine eLpNorm_sub_le_of_dist_bdd μ (by norm_num) measurableSet_closedBall.nullMeasurableSet hε.le
    (((φ.continuous_normed).aestronglyMeasurable.convolution (lsmul ℝ ℝ)
      hcont.aestronglyMeasurable).sub hcont.aestronglyMeasurable) hdist
    (supp_bump_conv_subset hR φ hφ1) ?_
  exact (subset_tsupport _).trans (hR.trans (closedBall_subset_closedBall (by linarith)))

end Bump

/-! ## 4.  The theorem: mollifications converge in `L²` -/

section Main

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {μ : Measure G} [μ.IsAddHaarMeasure]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

theorem tendsto_eLpNorm_bump_convolution_sub
    {ι : Type*} {φ : ι → ContDiffBump (0 : G)} {l : Filter ι}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {g : G → E'} (hg : MemLp g 2 μ) :
    Tendsto (fun i => eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g) 2 μ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_top_or_lt_top ε with rfl | hεtop
  · exact Eventually.of_forall fun _ => le_top
  -- split `ε` into three
  set η : ℝ≥0∞ := ε / 3 with hηdef
  have hη0 : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  have hηtop : η ≠ (⊤ : ℝ≥0∞) := (ENNReal.div_lt_top hεtop.ne (by norm_num)).ne
  have hsum : η + η + η = ε := by
    have h : (3:ℝ≥0∞) * (ε / 3) = ε := ENNReal.mul_div_cancel' (by simp) (by simp)
    calc η + η + η = 3 * (ε / 3) := by rw [hηdef]; ring
      _ = ε := h
  set e : ℝ := η.toReal with hedef
  have he0 : 0 < e := ENNReal.toReal_pos hη0.ne' hηtop
  have hee : ENNReal.ofReal e = η := ENNReal.ofReal_toReal hηtop
  -- density of `C_c^∞` in `L²`
  obtain ⟨h, hhcs, hhsmooth, hhbound⟩ :=
    hg.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) he0
  have hhcont : Continuous h := hhsmooth.continuous
  have hhmem : MemLp h 2 μ := hhcont.memLp_of_hasCompactSupport hhcs
  have hghmem : MemLp (g - h) 2 μ := hg.sub hhmem
  have hgloc : LocallyIntegrable g μ := hg.locallyIntegrable (by norm_num)
  have hhloc : LocallyIntegrable h μ := hhmem.locallyIntegrable (by norm_num)
  have hghloc : LocallyIntegrable (g - h) μ := hghmem.locallyIntegrable (by norm_num)
  have hghbound : eLpNorm (g - h) 2 μ ≤ η := hee ▸ hhbound
  -- a radius containing the support of `h`
  obtain ⟨R, hR⟩ := hhcs.isCompact.isBounded.subset_closedBall (0 : G)
  -- pick the real `c` for step (ii)
  set M : ℝ≥0∞ := μ (closedBall (0:G) (R + 1)) ^ (1 / (2:ℝ≥0∞).toReal) with hMdef
  have hMtop : M ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  set M' : ℝ≥0∞ := M + 1 with hM'def
  have hM'0 : M' ≠ 0 := by simp [hM'def]
  have hM'top : M' ≠ (⊤ : ℝ≥0∞) := by simp [hM'def, hMtop]
  have hdivtop : η / M' ≠ (⊤ : ℝ≥0∞) := ENNReal.div_ne_top hηtop hM'0
  have hdiv0 : 0 < η / M' := ENNReal.div_pos hη0.ne' hM'top
  set c : ℝ := (η / M').toReal with hcdef
  have hc0 : 0 < c := ENNReal.toReal_pos hdiv0.ne' hdivtop
  have hcofReal : ENNReal.ofReal c = η / M' := ENNReal.ofReal_toReal hdivtop
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := eLpNorm_bump_conv_sub_le (μ := μ) hhcont hhcs hR hc0
  filter_upwards [hφ.eventually (Iio_mem_nhds hδ0)] with i hi
  have hiδ : (φ i).rOut ≤ δ := le_of_lt hi
  -- convolution exists everywhere against a locally integrable function
  have hex : ∀ f : G → E', LocallyIntegrable f μ →
      ConvolutionExists ((φ i).normed μ) f (lsmul ℝ ℝ) μ := fun f hf =>
    ((φ i).hasCompactSupport_normed).convolutionExists_left _ (φ i).continuous_normed hf
  -- the three-term decomposition
  have hdecomp : ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g
      = ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h))
        + ((((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) + (h - g)) := by
    funext x
    have hd := (hex _ hghloc x).distrib_add (hex _ hhloc x)
    have hgh' : (g - h) + h = g := by funext y; simp
    rw [hgh'] at hd
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hd]
    abel
  -- continuity (hence measurability) of the mollified pieces
  have hcA : Continuous ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) :=
    (((φ i).hasCompactSupport_normed).contDiff_convolution_left (n := 0) _
      (φ i).contDiff_normed hghloc).continuous
  have hcB : Continuous ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) :=
    (((φ i).hasCompactSupport_normed).contDiff_convolution_left (n := 0) _
      (φ i).contDiff_normed hhloc).continuous
  have hmA : AEStronglyMeasurable ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) μ :=
    hcA.aestronglyMeasurable
  have hmB : AEStronglyMeasurable (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) μ :=
    hcB.aestronglyMeasurable.sub hhcont.aestronglyMeasurable
  have hmC : AEStronglyMeasurable (h - g) μ :=
    hhcont.aestronglyMeasurable.sub hg.aestronglyMeasurable
  -- the three estimates
  have hA : eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) 2 μ ≤ η := by
    refine le_trans ?_ hghbound
    exact eLpNorm_convolution_two_le (φ i).continuous_normed.measurable
      (φ i).nonneg_normed (φ i).integrable_normed ((φ i).integral_normed)
      hghmem.aestronglyMeasurable
  have hB : eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ ≤ η := by
    refine (hδ (φ i) hiδ).trans ?_
    rw [hcofReal]
    calc η / M' * M ≤ η / M' * M' := by gcongr; exact le_self_add
      _ = η := ENNReal.div_mul_cancel hM'0 hM'top
  have hC : eLpNorm (h - g) 2 μ ≤ η := by
    rw [eLpNorm_sub_comm]; exact hghbound
  calc eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) - g) 2 μ
      = eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h))
          + ((((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) + (h - g))) 2 μ := by rw [hdecomp]
    _ ≤ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) 2 μ
          + eLpNorm ((((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) + (h - g)) 2 μ :=
        eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] (g - h)) 2 μ
          + (eLpNorm (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] h) - h) 2 μ + eLpNorm (h - g) 2 μ) := by
        gcongr
        exact eLpNorm_add_le (by norm_num)
    _ ≤ η + (η + η) := by gcongr
    _ = ε := by rw [← hsum]; ring

end Main

end Mollify

/-- A sequence of bumps that shrink to the origin. -/
def shrinkBump (n : ℕ) : ContDiffBump (0 : E3) :=
  ⟨((n : ℝ) + 2)⁻¹ / 2, ((n : ℝ) + 2)⁻¹, by positivity, half_lt_self (by positivity)⟩

theorem shrinkBump_tendsto : Tendsto (fun n => (shrinkBump n).rOut) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  exact h

theorem shrinkBump_le_one (n : ℕ) : (shrinkBump n).rOut ≤ 1 := by
  show ((n : ℝ) + 2)⁻¹ ≤ 1
  exact inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)

/-- `W` is the weak gradient of `w`. -/
def HasWeakGrad (w : E3 → ℝ) (W : E3 → E3) : Prop :=
  ∀ φ : E3 → ℝ, IsTest φ → ∀ v : E3, ∫ x, w x * fderiv ℝ φ x v = -∫ x, ⟪W x, v⟫ * φ x

/-- The derivative of a mollified function is the mollified weak gradient. -/
theorem fderiv_mollify {w : E3 → ℝ} {W : E3 → E3} (hw : LocallyIntegrable w) (hW : LocallyIntegrable W) (hg : HasWeakGrad w W)
    (b : ContDiffBump (0 : E3)) (x v : E3) :
    fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ, volume] w) x v = ⟪(b.normed volume ⋆[lsmul ℝ ℝ, volume] W) x, v⟫ := by
  have hs : HasCompactSupport (b.normed (volume : Measure E3)) := b.hasCompactSupport_normed
  have hd : ContDiff ℝ ∞ (b.normed (volume : Measure E3)) := b.contDiff_normed
  have h1 := hs.hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hd.of_le (by simp)) hw x
  have hφ : IsTest (fun y => b.normed volume (x - y)) :=
    ⟨hd.comp (contDiff_const.sub contDiff_id), hs.comp_homeomorph (Homeomorph.subLeft x)⟩
  have hD : ∀ y, fderiv ℝ (fun y => b.normed volume (x - y)) y v = -fderiv ℝ (b.normed volume) (x - y) v := by
    intro y
    have h2 : HasFDerivAt (fun y => b.normed volume (x - y)) ((fderiv ℝ (b.normed volume) (x - y)).comp (-ContinuousLinearMap.id ℝ E3)) y :=
      ((hd.differentiable (by simp) (x - y)).hasFDerivAt).comp y ((hasFDerivAt_id y).const_sub x)
    rw [h2.fderiv]; simp
  have h3 := hg _ hφ v
  rw [h1.fderiv, convolution_eq_swap, convolution_eq_swap]
  have hi1 : Integrable (fun y => ((lsmul ℝ ℝ).precompL E3 (fderiv ℝ (b.normed volume) (x - y))) (w y)) := by
    have := (hs.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL E3) (hd.continuous_fderiv (by simp)) hw x
    exact this.integrable_swap
  have hi2 : Integrable (fun y => (lsmul ℝ ℝ (b.normed volume (x - y))) (W y)) :=
    (hs.convolutionExists_left (lsmul ℝ ℝ) hd.continuous hW x).integrable_swap
  rw [ContinuousLinearMap.integral_apply hi1, real_inner_comm, ← integral_inner hi2]
  simp_rw [hD, mul_neg, integral_neg, neg_inj] at h3
  rw [show (fun y => (((lsmul ℝ ℝ).precompL E3 (fderiv ℝ (b.normed volume) (x - y))) (w y)) v) =
    fun y => w y * fderiv ℝ (b.normed volume) (x - y) v from funext fun y => by simp [mul_comm], h3]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [lsmul_apply, inner_smul_right, real_inner_comm]
  ring

/-- A function whose weak gradient is zero is constant. -/
theorem HasWeakGrad.ae_const {w : E3 → ℝ} (hw : LocallyIntegrable w) (hg : HasWeakGrad w 0) : ∃ c : ℝ, w =ᵐ[volume] fun _ => c := by
  have hc : ∀ n x y, ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] w) x = ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] w) y := by
    intro n
    have hd : ContDiff ℝ ∞ ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] w) :=
      (shrinkBump n).hasCompactSupport_normed.contDiff_convolution_left _ (shrinkBump n).contDiff_normed hw
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (hd.differentiable (by simp)) fun x => ?_
    ext v
    rw [fderiv_mollify hw (locallyIntegrable_zero) hg]
    simp [convolution]
  have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := shrinkBump) (μ := (volume : Measure E3)) shrinkBump_tendsto (K := 2)
    (Eventually.of_forall fun n => by show ((n : ℝ) + 2)⁻¹ ≤ 2 * (((n : ℝ) + 2)⁻¹ / 2); linarith) hw
  obtain ⟨x₀, hx₀⟩ := ha.exists
  refine ⟨w x₀, ?_⟩
  filter_upwards [ha] with x hx
  refine tendsto_nhds_unique hx (hx₀.congr fun n => hc n x₀ x)

/-- `f` is square integrable on bounded sets. -/
def LocSq {F : Type*} [NormedAddCommGroup F] (f : E3 → F) : Prop := ∀ R : ℝ, MemLp f 2 (volume.restrict (closedBall 0 R))

theorem tendsto_integral_inner {ι : Type*} {l : Filter ι} {μ : Measure E3} {f : ι → E3 → E3} {f₀ g : E3 → E3} (hf : ∀ i, MemLp (f i) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg : MemLp g 2 μ) (h : Tendsto (fun i => eLpNorm (f i - f₀) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ⟪f i x, g x⟫ ∂μ) l (𝓝 (∫ x, ⟪f₀ x, g x⟫ ∂μ)) := by
  have h1 : Tendsto (fun i => (hf i).toLp (f i)) l (𝓝 (hf₀.toLp f₀)) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).mpr h
  have h2 : Tendsto (fun i => ⟪(hf i).toLp (f i), hg.toLp g⟫) l (𝓝 ⟪hf₀.toLp f₀, hg.toLp g⟫) := h1.inner tendsto_const_nhds
  have e : ∀ (a : E3 → E3) (ha : MemLp a 2 μ), ⟪ha.toLp a, hg.toLp g⟫ = ∫ x, ⟪a x, g x⟫ ∂μ := by
    intro a ha
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hg.coeFn_toLp] with x hx hx'
    rw [hx, hx']
  simpa only [e] using h2

/-- The weak gradient of a function with bounded support is orthogonal to a field without divergence. -/
theorem HasWeakGrad.pairing {w : E3 → ℝ} {W F : E3 → E3} (hw : LocallyIntegrable w) (hg : HasWeakGrad w W) (hW : MemLp W 2 volume)
    (hws : HasCompactSupport w) (hWs : HasCompactSupport W) (hF : HasWeakDiv F 0) (hF₂ : LocSq F) : ∫ x, ⟪W x, F x⟫ = 0 := by
  obtain ⟨R, hR⟩ := hWs.isCompact.isBounded.subset_closedBall (0 : E3)
  set K : Set E3 := closedBall 0 (R + 1)
  have hWl : LocallyIntegrable W := hW.locallyIntegrable (by norm_num)
  let W' : ℕ → E3 → E3 := fun n => (shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] W
  have hW'c : ∀ n, Continuous (W' n) := fun n =>
    ((shrinkBump n).hasCompactSupport_normed.contDiff_convolution_left (n := 0) _ (shrinkBump n).contDiff_normed hWl).continuous
  have hW's : ∀ n, support (W' n) ⊆ K := fun n => Mollify.supp_bump_conv_subset hR _ (shrinkBump_le_one n)
  have hW'L : ∀ n, MemLp (W' n) 2 volume := fun n =>
    (hW'c n).memLp_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hW's n))
  have h0 : ∀ n, ∫ x in K, ⟪W' n x, F x⟫ = 0 := by
    intro n
    have ht : IsTest ((shrinkBump n).normed volume ⋆[lsmul ℝ ℝ, volume] w) :=
      ⟨(shrinkBump n).hasCompactSupport_normed.contDiff_convolution_left _ (shrinkBump n).contDiff_normed hw,
        (shrinkBump n).hasCompactSupport_normed.convolution _ hws⟩
    have h1 := hF.2.2 _ ht
    simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← h1]
    · exact integral_congr_ae (ae_of_all _ fun x => (fderiv_mollify hw hWl hg _ x (F x)).symm)
    · intro x hx
      have : W' n x = 0 := by by_contra h; exact hx (hW's n h)
      rw [this, inner_zero_left]
  have h2 := tendsto_integral_inner (μ := volume.restrict K) (fun n => (hW'L n).restrict K) (hW.restrict K) (hF₂ (R + 1)) (l := atTop) (by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Mollify.tendsto_eLpNorm_bump_convolution_sub shrinkBump_tendsto hW) (fun n => zero_le) fun n => ?_
    exact eLpNorm_mono_measure _ Measure.restrict_le_self)
  simp only [h0] at h2
  have h3 := tendsto_nhds_unique tendsto_const_nhds h2
  rw [h3, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have : W x = 0 := by
    by_contra h
    exact hx (closedBall_subset_closedBall (by linarith) (hR (subset_tsupport _ h)))
  rw [this, inner_zero_left]

/-- The product rule for a weak gradient and a smooth function. -/
theorem HasWeakGrad.smul {w : E3 → ℝ} {W : E3 → E3} (hw : LocallyIntegrable w) (hW : LocallyIntegrable W) (hg : HasWeakGrad w W)
    {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) : HasWeakGrad (fun x => ψ x * w x) (fun x => ψ x • W x + w x • gradient ψ x) := by
  intro φ hφ v
  have ht : IsTest (fun x => ψ x * φ x) := ⟨hψ.mul hφ.1, hφ.2.mul_left⟩
  have h1 := hg _ ht v
  have hD : ∀ x, fderiv ℝ (fun x => ψ x * φ x) x v = ψ x * fderiv ℝ φ x v + φ x * fderiv ℝ ψ x v := by
    intro x
    rw [fderiv_fun_mul (hψ.differentiable (by simp) x) (hφ.1.differentiable (by simp) x)]
    simp
  have c1 : Continuous fun x => ψ x * fderiv ℝ φ x v := hψ.continuous.mul ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
  have c2 : Continuous fun x => φ x * fderiv ℝ ψ x v := hφ.1.continuous.mul ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have s1 : HasCompactSupport fun x => ψ x * fderiv ℝ φ x v := ((hφ.2.fderiv_apply (𝕜 := ℝ) v)).mul_left
  have s2 : HasCompactSupport fun x => φ x * fderiv ℝ ψ x v := hφ.2.mul_right
  have i1 : Integrable fun x => w x * (ψ x * fderiv ℝ φ x v) := hw.integrable_smul_right_of_hasCompactSupport c1 s1
  have i2 : Integrable fun x => w x * (φ x * fderiv ℝ ψ x v) := hw.integrable_smul_right_of_hasCompactSupport c2 s2
  have i3 : Integrable fun x => ⟪W x, v⟫ * (ψ x * φ x) := by
    have : LocallyIntegrable fun x => ⟪W x, v⟫ := fun x => by
      obtain ⟨s, hs, hi⟩ := hW x
      exact ⟨s, hs, hi.inner_const v⟩
    exact this.integrable_smul_right_of_hasCompactSupport ht.1.continuous ht.2
  simp_rw [hD, mul_add] at h1
  rw [integral_add i1 i2] at h1
  have e1 : (∫ x, ψ x * w x * fderiv ℝ φ x v) = ∫ x, w x * (ψ x * fderiv ℝ φ x v) := integral_congr_ae (ae_of_all _ fun x => by ring)
  have e2 : (∫ x, ⟪ψ x • W x + w x • gradient ψ x, v⟫ * φ x) = (∫ x, ⟪W x, v⟫ * (ψ x * φ x)) + ∫ x, w x * (φ x * fderiv ℝ ψ x v) := by
    rw [← integral_add i3 i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [inner_add_left, real_inner_smul_left, gradient, InnerProductSpace.toDual_symm_apply]
    ring
  rw [e1, e2]
  linarith

end MagneticThreshold

end
