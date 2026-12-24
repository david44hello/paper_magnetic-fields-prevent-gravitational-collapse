/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.RelAlgebra

/-! # The charge at infinity, and Theorem 11 -/

@[expose] public section

open MeasureTheory Filter Topology Set Manifold
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

/-- The weight that is `θ (|e x| / r)` in the end and `1` elsewhere. -/
def endCutoff (e : OpenPartialHomeomorph M E3) (θ : ℝ → ℝ) (r : ℝ) (x : M) : ℝ :=
  open Classical in if x ∈ e.source then θ (‖e x‖ / r) else 1

theorem endCutoff_eventually_one [T2Space M] [LocallyCompactSpace M] {e : OpenPartialHomeomorph M E3} {θ : ℝ → ℝ} (h₁ : ∀ s, s ≤ 1 → θ s = 1) {R₀ r : ℝ}
    (hR₀ : 0 < R₀) (hr : R₀ < r) (ht : e.target = {y | R₀ < ‖y‖}) (hl : ∀ A : Set M, IsCompact A → ∃ r : ℝ, ∀ x ∈ A ∩ e.source, ‖e x‖ ≤ r)
    {x : M} (hx : x ∉ e.source) : endCutoff e θ r =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds x
  obtain ⟨r', hr'⟩ := hl C hC
  have hshell : IsCompact {y : E3 | r ≤ ‖y‖ ∧ ‖y‖ ≤ r'} := by
    refine (isCompact_closedBall (0 : E3) r').of_isClosed_subset ?_ (fun y hy => by simpa using hy.2)
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hsub : {y : E3 | r ≤ ‖y‖ ∧ ‖y‖ ≤ r'} ⊆ e.target := by
    intro y hy
    rw [ht]
    exact lt_of_lt_of_le hr hy.1
  have hS : IsCompact (e.symm '' {y : E3 | r ≤ ‖y‖ ∧ ‖y‖ ≤ r'}) := hshell.image_of_continuousOn (e.continuousOn_symm.mono hsub)
  have hxS : x ∉ e.symm '' {y : E3 | r ≤ ‖y‖ ∧ ‖y‖ ≤ r'} := by
    rintro ⟨y, hy, rfl⟩
    exact hx (e.map_target (hsub hy))
  filter_upwards [hxC, hS.isClosed.isOpen_compl.mem_nhds hxS] with z hz hzS
  unfold endCutoff
  split_ifs with h
  · apply h₁
    have h2 : ‖e z‖ < r := by
      by_contra hcon
      push Not at hcon
      exact hzS ⟨e z, ⟨hcon, hr' z ⟨hz, h⟩⟩, e.left_inv h⟩
    rw [div_le_one (hR₀.trans hr)]
    exact h2.le
  · rfl

theorem endCutoff_eventually_source {e : OpenPartialHomeomorph M E3} {θ : ℝ → ℝ} {r : ℝ} {x : M} (hx : x ∈ e.source) :
    endCutoff e θ r =ᶠ[𝓝 x] (fun y : E3 => θ (‖y‖ / r)) ∘ e := by
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  simp [endCutoff, hz]

theorem hasFDerivAt_radial {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (r : ℝ) {y : E3} (hy : y ≠ 0) (w : E3) :
    DifferentiableAt ℝ (fun y : E3 => θ (‖y‖ / r)) y ∧
      fderiv ℝ (fun y : E3 => θ (‖y‖ / r)) y w = deriv θ (‖y‖ / r) / r * ⟪w, ‖y‖⁻¹ • y⟫ := by
  have hn : HasFDerivAt (fun y : E3 => ‖y‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
    have h0 : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2) (2 • innerSL ℝ y) y := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 := h0.sqrt (by positivity)
    have h2 : (fun y : E3 => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
      funext z
      exact Real.sqrt_sq (norm_nonneg z)
    rw [h2] at h1
    convert h1 using 1
    rw [Real.sqrt_sq hpos.le]
    ext v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖ / r) (r⁻¹ • (‖y‖⁻¹ • innerSL ℝ y)) y := by
    simpa [div_eq_mul_inv] using hn.mul_const r⁻¹
  have h2 : HasDerivAt θ (deriv θ (‖y‖ / r)) (‖y‖ / r) := ((hθ.differentiable (by simp)) _).hasDerivAt
  have h3 := h2.comp_hasFDerivAt y h1
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 : fderiv ℝ (fun y : E3 => θ (‖y‖ / r)) y = deriv θ (‖y‖ / r) • (r⁻¹ • (‖y‖⁻¹ • innerSL ℝ y)) := h3.fderiv
  rw [h4]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_right, real_inner_comm y w]
  ring

theorem contMDiff_endCutoff [IsManifold (𝓡 3) ∞ M] [T2Space M] [LocallyCompactSpace M] {e : OpenPartialHomeomorph M E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h₁ : ∀ s, s ≤ 1 → θ s = 1) {R₀ r : ℝ}
    (hR₀ : 0 < R₀) (hr : R₀ < r) (ht : e.target = {y | R₀ < ‖y‖}) (hl : ∀ A : Set M, IsCompact A → ∃ r : ℝ, ∀ x ∈ A ∩ e.source, ‖e x‖ ≤ r) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (endCutoff e θ r) := by
  intro x
  by_cases hx : x ∈ e.source
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (endCutoff_eventually_source hx)
    have hy : e x ≠ 0 := by
      have h := e.map_source hx
      rw [ht] at h
      exact norm_pos_iff.1 (hR₀.trans h)
    have h1 : ContDiffAt ℝ ∞ (fun y : E3 => θ (‖y‖ / r)) (e x) :=
      hθ.contDiffAt.comp (e x) ((contDiffAt_norm ℝ hy).div_const r)
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e x :=
      (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)
    exact h1.contMDiffAt.comp x h2
  · exact contMDiffAt_const.congr_of_eventuallyEq (endCutoff_eventually_one h₁ hR₀ hr ht hl hx)

/-- The derivative of the weight along a vector field, in the end. -/
theorem mfderiv_endCutoff [IsManifold (𝓡 3) ∞ M] {e : OpenPartialHomeomorph M E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {R₀ r : ℝ}
    (hR₀ : 0 < R₀) (ht : e.target = {y | R₀ < ‖y‖}) (F : ∀ x : M, TangentSpace (𝓡 3) x) {x : M} (hx : x ∈ e.source) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (endCutoff e θ r) x (F x) =
      deriv θ (‖e x‖ / r) / r * ⟪WithLp.toLp 2 (fun i => comp₁ e F i (e x)), ‖e x‖⁻¹ • e x⟫ := by
  have hy : e x ≠ 0 := by
    have h := e.map_source hx
    rw [ht] at h
    exact norm_pos_iff.1 (hR₀.trans h)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) e x :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  let w : E3 := mfderiv (𝓡 3) (𝓡 3) e x (F x)
  obtain ⟨h3, h4⟩ := hasFDerivAt_radial hθ r hy w
  rw [(endCutoff_eventually_source hx).mfderiv_eq, mfderiv_comp x h3.mdifferentiableAt h2, mfderiv_eq_fderiv]
  have h5 : (WithLp.toLp 2 (fun i => comp₁ e F i (e x)) : E3) = w := by
    ext i
    simp only [comp₁, w]
    rw [e.left_inv hx]
  rw [h5]
  exact h4

/-- In the end the volume has the density `√(det g)`. -/
theorem map_volume_end [MeasurableSpace M] [BorelSpace M] {g : BilinField M} {vol : Measure M} (hvol : IsVolume g vol) {e : OpenPartialHomeomorph M E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) :
    (vol.restrict e.source).map e = (volume.restrict e.target).withDensity fun y => ENNReal.ofReal √(gMat e g y).det := by
  have hem : AEMeasurable e (vol.restrict e.source) := e.continuousOn.aemeasurable e.open_source.measurableSet
  ext A hA
  have hmeas : MeasurableSet (e ⁻¹' A ∩ e.source) := by
    have h1 : MeasurableSet (e.source.restrict e ⁻¹' A) := (continuousOn_iff_continuous_restrict.1 e.continuousOn).measurable hA
    have h2 := e.open_source.measurableSet.subtype_image h1
    convert h2 using 1
    ext x
    constructor
    · rintro ⟨hxA, hx⟩
      exact ⟨⟨x, hx⟩, hxA, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzA, rfl⟩
      exact ⟨hzA, hz⟩
  have himg : e '' (e ⁻¹' A ∩ e.source) = A ∩ e.target := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxA, hx⟩, rfl⟩
      exact ⟨hxA, e.map_source hx⟩
    · rintro ⟨hyA, hy⟩
      exact ⟨e.symm y, ⟨by simpa [e.right_inv hy] using hyA, e.map_target hy⟩, e.right_inv hy⟩
  rw [Measure.map_apply_of_aemeasurable hem hA, Measure.restrict_apply' e.open_source.measurableSet, hvol e he _ inter_subset_right hmeas, himg,
    withDensity_apply _ hA, Measure.restrict_restrict hA]

/-- The charge at infinity of a field with the weak divergence `4 π D` is the integral of `D`. -/
theorem total_charge_eq [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {g K : BilinField M}
    {vol : Measure M} (hvol : IsVolume g vol) {F : ∀ x : M, TangentSpace (𝓡 3) x} {D : M → ℝ}
    (hdiv : HasWeakDivOn vol F fun x => 4 * Real.pi * D x) (hD : Integrable D vol) {e : OpenPartialHomeomorph M E3}
    (hFm : ∀ i, AEStronglyMeasurable (comp₁ e F i) (volume.restrict e.target))
    {dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} {R₀ : ℝ} (hend : IsFlatEnd g K F e dg R₀) : IsTotalCharge e g F (∫ x, D x ∂vol) := by
  intro θ hθ h₁ h₂
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E3 M
  have hR₀ := hend.pos
  have ht := hend.target
  have hsm : ∀ r, R₀ < r → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (endCutoff e θ r) := fun r hr =>
    contMDiff_endCutoff hend.chart hθ h₁ hR₀ hr ht hend.leaves
  -- the flux is the integral of the density against the weight
  have key : ∀ r, R₀ < r → ∫ y, -(deriv θ (‖y‖ / r) / r) *
      ⟪(WithLp.toLp 2 fun i => (4 * Real.pi)⁻¹ * √(gMat e g y).det * comp₁ e F i y : E3), ‖y‖⁻¹ • y⟫ = ∫ x, D x * endCutoff e θ r x ∂vol := by
    intro r hr
    have hr₀ : 0 < r := hR₀.trans hr
    have hcs : HasCompactSupport (endCutoff e θ r) := by
      refine HasCompactSupport.intro (hend.compact_core (2 * r) (by linarith)) (fun x hx => ?_)
      rw [mem_compl_iff, not_not] at hx
      simp only [endCutoff, hx.1, if_true]
      exact h₂ _ ((le_div_iff₀ hr₀).2 hx.2.le)
    have h3 := hdiv _ (hsm r hr) hcs
    let H : E3 → ℝ := fun y => deriv θ (‖y‖ / r) / r * ⟪(WithLp.toLp 2 (fun i => comp₁ e F i y) : E3), ‖y‖⁻¹ • y⟫
    have h4 : ∫ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (endCutoff e θ r) x (F x) ∂vol = ∫ x in e.source, H (e x) ∂vol := by
      have h5 : ∫ x in e.source, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (endCutoff e θ r) x (F x) ∂vol = ∫ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (endCutoff e θ r) x (F x) ∂vol := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
        rw [(endCutoff_eventually_one h₁ hR₀ hr ht hend.leaves hx).mfderiv_eq, mfderiv_const]
        rfl
      rw [← h5]
      · refine setIntegral_congr_fun e.open_source.measurableSet (fun x hx => ?_)
        exact mfderiv_endCutoff hend.chart hθ hR₀ ht F hx
    have hθ' : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
    have hac : (volume.restrict e.target).withDensity (fun y => ENNReal.ofReal √(gMat e g y).det) ≪ volume.restrict e.target :=
      withDensity_absolutelyContinuous _ _
    have hFv : AEStronglyMeasurable (fun y => (WithLp.toLp 2 (fun i => comp₁ e F i y) : E3)) (volume.restrict e.target) := by
      have h5 : AEMeasurable (fun y => fun i => comp₁ e F i y) (volume.restrict e.target) := aemeasurable_pi_iff.2 fun i => (hFm i).aemeasurable
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp_aemeasurable h5).aestronglyMeasurable
    have hHm : AEStronglyMeasurable H (volume.restrict e.target) := by
      have h6 : AEStronglyMeasurable (fun y : E3 => ‖y‖⁻¹ • y) (volume.restrict e.target) :=
        ((measurable_norm.inv).smul measurable_id).aestronglyMeasurable
      have h7 : AEStronglyMeasurable (fun y : E3 => deriv θ (‖y‖ / r) / r) (volume.restrict e.target) :=
        ((hθ'.comp (continuous_norm.div_const r)).div_const r).aestronglyMeasurable
      exact h7.mul (hFv.inner h6)
    have hgm : ∀ i j, AEMeasurable (comp₂ e g i j) (volume.restrict e.target) := fun i j =>
      (hend.deriv 0 i j).1.aestronglyMeasurable.aemeasurable
    have hdet : AEMeasurable (fun y => √(gMat e g y).det) (volume.restrict e.target) := by
      refine Real.continuous_sqrt.measurable.comp_aemeasurable ?_
      simp only [Matrix.det_fin_three, gMat, Matrix.of_apply]
      have a00 := hgm 0 0
      have a01 := hgm 0 1
      have a02 := hgm 0 2
      have a10 := hgm 1 0
      have a11 := hgm 1 1
      have a12 := hgm 1 2
      have a20 := hgm 2 0
      have a21 := hgm 2 1
      have a22 := hgm 2 2
      fun_prop
    have h8 : ∫ x in e.source, H (e x) ∂vol = ∫ y in e.target, √(gMat e g y).det * H y := by
      have h9 := map_volume_end hvol hend.chart
      have hem : AEMeasurable e (vol.restrict e.source) := e.continuousOn.aemeasurable e.open_source.measurableSet
      have h10 : AEStronglyMeasurable H ((vol.restrict e.source).map e) := by
        rw [h9]
        exact hHm.mono_ac hac
      rw [← integral_map hem h10, h9, integral_withDensity_eq_integral_toReal_smul₀ hdet.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    have h11 : ∫ y in e.target, √(gMat e g y).det * H y = ∫ y, √(gMat e g y).det * H y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)
      rw [ht] at hy
      have h12 : ‖y‖ / r < 1 := by
        rw [div_lt_one hr₀]
        exact lt_of_le_of_lt (not_lt.1 hy) hr
      have h13 : deriv θ (‖y‖ / r) = 0 := by
        have h14 : θ =ᶠ[𝓝 (‖y‖ / r)] fun _ => 1 := by
          filter_upwards [Iio_mem_nhds h12] with s hs
          exact h₁ s hs.le
        rw [h14.deriv_eq, deriv_const]
      simp [H, h13]
    have h15 : ∀ y, -(deriv θ (‖y‖ / r) / r) * ⟪(WithLp.toLp 2 fun i => (4 * Real.pi)⁻¹ * √(gMat e g y).det * comp₁ e F i y : E3), ‖y‖⁻¹ • y⟫ =
        -(4 * Real.pi)⁻¹ * (√(gMat e g y).det * H y) := by
      intro y
      have h16 : (WithLp.toLp 2 fun i => (4 * Real.pi)⁻¹ * √(gMat e g y).det * comp₁ e F i y : E3) =
          ((4 * Real.pi)⁻¹ * √(gMat e g y).det) • (WithLp.toLp 2 (fun i => comp₁ e F i y) : E3) := by
        ext i
        simp
      rw [h16, real_inner_smul_left]
      simp only [H]
      ring
    simp_rw [h15]
    rw [integral_const_mul, ← h11, ← h8, ← h4, h3]
    have h17 : ∫ x, 4 * Real.pi * D x * endCutoff e θ r x ∂vol = 4 * Real.pi * ∫ x, D x * endCutoff e θ r x ∂vol := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      ring
    rw [h17]
    have hpi : (4 * Real.pi) ≠ 0 := by positivity
    field_simp
  -- a bound for the weights
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s, |θ s| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hθ.continuous.continuousOn
    refine ⟨max C 1, fun s => ?_⟩
    by_cases hs : s ≤ 1
    · rw [h₁ s hs]
      simp
    · by_cases hs' : 2 ≤ s
      · rw [h₂ s hs']
        simp
      · push Not at hs hs'
        exact (hC s ⟨hs.le, hs'.le⟩).trans (le_max_left _ _)
  have hC₁ : 1 ≤ C := by simpa [h₁ 1 le_rfl] using hC 1
  have hlim : Tendsto (fun r : ℝ => ∫ x, D x * endCutoff e θ r x ∂vol) atTop (𝓝 (∫ x, D x ∂vol)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |D x| * C) ?_ ?_ (hD.abs.mul_const C) ?_
    · filter_upwards [eventually_gt_atTop R₀] with r hr
      exact hD.aestronglyMeasurable.mul (hsm r hr).continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun r => ae_of_all _ fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold endCutoff
      split_ifs
      · exact hC _
      · simpa using hC₁
    · refine ae_of_all _ fun x => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 ‖e x‖)] with r hr
      have h0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
      have h1 : ‖e x‖ < r := lt_of_le_of_lt (le_max_right _ _) hr
      unfold endCutoff
      split_ifs
      · rw [h₁ _ ((div_le_one h0).2 h1.le), mul_one]
      · rw [mul_one]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop R₀] with r hr
  exact (key r hr).symm

/-- The limit of the mean fluxes is unique. -/
theorem HasFluxAtInfinity.unique {J : E3 → E3} {c c' : ℝ} (h : HasFluxAtInfinity J c) (h' : HasFluxAtInfinity J c') : c = c' := by
  let θ : ℝ → ℝ := fun s => Real.smoothTransition (2 - s)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h₁ : ∀ s, s ≤ 1 → θ s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
  have h₂ : ∀ s, 2 ≤ s → θ s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  exact tendsto_nhds_unique (h θ hθ h₁ h₂) (h' θ hθ h₁ h₂)

theorem prove_theorem_gr (hBC : ChargedPositiveMass) [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M] (hor : IsOrientable M) {g K : BilinField M} {vol : Measure M} (hg : IsMetric g) (hvol : IsVolume g vol) (hcomp : IsCompleteMetric g)
    {v B : ∀ x : M, TangentSpace (𝓡 3) x} {en p ρ₀ : M → ℝ} (hv : ∀ x, g x (v x) (v x) < 1)
    (hcon : SatisfiesConstraints g K (fluidEnergy g v B en p) (fluidMomentum g v B en p))
    (hi₁ : ∀ x, 0 ≤ en x) (hi₂ : ∀ x, ρ₀ x ^ 2 + p x ^ 2 ≤ en x ^ 2) {h : M → ℝ}
    (hh : ∀ x, |h x| ≤ 1 - perpSpeed g v B x) (hdiv : HasWeakDivOn vol (fun x => h x • B x) fun x => 4 * Real.pi * restDensity g v ρ₀ x)
    (hW : IsW12Field fun x => h x • B x) {e : OpenPartialHomeomorph M E3} {dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} {R₀ : ℝ}
    (hend : IsFlatEnd g K (fun x => h x • B x) e dg R₀) (hen : Integrable (fluidEnergy g v B en p) vol)
    (hmom : Integrable (fun x => coNorm g x (fluidMomentum g v B en p x)) vol) (hD : Integrable (restDensity g v ρ₀) vol) :
    ∃ (E : ℝ) (P : E3), IsTotalEnergy dg E ∧ IsTotalMomentum e K P ∧ √(‖P‖ ^ 2 + (∫ x, restDensity g v ρ₀ x ∂vol) ^ 2) ≤ E ∧
      ∫ x, restDensity g v ρ₀ x ∂vol ≤ √(E ^ 2 - ‖P‖ ^ 2) := by
  obtain ⟨E, P, Q, hE, hP, hQ, hle⟩ := hBC M hor g K vol (fluidEnergy g v B en p) (fluidMomentum g v B en p) (fun x => h x • B x) (restDensity g v ρ₀) e dg R₀
    hg hvol hcomp hcon hW hend hdiv hen hmom hD (ae_of_all _ fun x => fluid_dominant hg x (hv x) (hi₁ x) (hi₂ x) (hh x))
  have hQ' : IsTotalCharge e g (fun x => h x • B x) (∫ x, restDensity g v ρ₀ x ∂vol) :=
    total_charge_eq hvol hdiv hD (fun i => (hW e hend.chart i).1.2) hend
  have hQe : Q = ∫ x, restDensity g v ρ₀ x ∂vol := HasFluxAtInfinity.unique hQ hQ'
  rw [hQe] at hle
  refine ⟨E, P, hE, hP, hle, ?_⟩
  have hE₀ : 0 ≤ E := (Real.sqrt_nonneg _).trans hle
  have h1 := (Real.sqrt_le_left hE₀).1 hle
  refine Real.le_sqrt_of_sq_le ?_
  linarith


end MagneticThreshold

end
