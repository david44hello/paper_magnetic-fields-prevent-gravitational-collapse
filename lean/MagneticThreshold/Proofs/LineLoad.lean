/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Frozen
public import MagneticThreshold.Proofs.Loading
public import MagneticThreshold.Proofs.SqueezeMap

/-! # Lines of a uniform field that has been deformed -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem lipschitz_of_eq_id {f : E3 → E3} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : ∀ a, R ≤ ‖a‖ → f a = a) : ∃ K : ℝ≥0, LipschitzWith K f := by
  have h1 : HasCompactSupport (fun a => f a - a) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun a ha => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at ha
    rw [hR a ha.le, sub_self]
  obtain ⟨C, hC⟩ := (hf.sub contDiff_id).lipschitzWith_of_hasCompactSupport h1 (by simp)
  refine ⟨C + 1, ?_⟩
  have := hC.add LipschitzWith.id
  simpa using this

theorem fderiv_id_of_far {X : E3 → E3} {R : ℝ} (hR : ∀ a, R ≤ ‖a‖ → X a = a) {a : E3} (ha : R < ‖a‖) :
    fderiv ℝ X a = ContinuousLinearMap.id ℝ E3 := by
  have : X =ᶠ[𝓝 a] id := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds ha] with b hb using hR b (le_of_lt hb)
  rw [this.fderiv_eq, fderiv_id]

theorem exists_far (R : ℝ) : ∃ a : E3, R < ‖a‖ := by
  refine ⟨(|R| + 1) • ez, ?_⟩
  have h1 : ‖ez‖ = 1 := by
    have h := e3_norm_sq ez
    simp [ez] at h
    simpa [ez] using h
  rw [norm_smul, h1, mul_one, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  linarith [le_abs_self R]

theorem inverse_comp {X Y : E3 → E3} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (h₁ : Function.LeftInverse Y X) (a : E3) :
    (fderiv ℝ Y (X a)).comp (fderiv ℝ X a) = ContinuousLinearMap.id ℝ E3 := by
  have h3 := (hY.differentiable (by simp) (X a)).hasFDerivAt.comp a (hX.differentiable (by simp) a).hasFDerivAt
  have h4 : Y ∘ X = id := funext h₁
  rw [h4] at h3
  exact h3.unique (hasFDerivAt_id a)

theorem contDiff_det {f : E3 → E3 →L[ℝ] E3} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun a => (f a).det) := by
  have h : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun a => f a (EuclideanSpace.single i 1) j) := fun i j =>
    (contDiff_coord j).comp (hf.clm_apply contDiff_const)
  simp only [det_e3]
  exact ((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 2 1)).mul (h 1 2))).sub
    (((h 1 0).mul (h 0 1)).mul (h 2 2))).add (((h 1 0).mul (h 2 1)).mul (h 0 2))).add (((h 2 0).mul (h 0 1)).mul (h 1 2)) |>.sub
      (((h 2 0).mul (h 1 1)).mul (h 0 2))

theorem det_pos_of_far {X Y : E3 → E3} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (h₁ : Function.LeftInverse Y X)
    {R : ℝ} (hR : ∀ a, R ≤ ‖a‖ → X a = a) (a : E3) : 0 < (fderiv ℝ X a).det := by
  have h0 : ∀ a, (fderiv ℝ X a).det ≠ 0 := by
    intro a h
    have h3 := congrArg ContinuousLinearMap.det (inverse_comp hX hY h₁ a)
    have h4 : (fderiv ℝ Y (X a)).det * (fderiv ℝ X a).det = 1 := by
      simpa [ContinuousLinearMap.det] using h3
    rw [h, mul_zero] at h4
    exact zero_ne_one h4
  have hc : Continuous fun a => (fderiv ℝ X a).det := (contDiff_det (hX.fderiv_right (by simp))).continuous
  by_contra h
  obtain ⟨b, hb⟩ := exists_far R
  have hb1 : (fderiv ℝ X b).det = 1 := by
    rw [fderiv_id_of_far hR hb]; simp [ContinuousLinearMap.det]
  obtain ⟨c, hc'⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨a, not_lt.1 h⟩ ⟨b, by rw [hb1]; exact zero_le_one⟩
  exact h0 c hc'

theorem hasWeakDiv_const (v : E3) : HasWeakDiv (fun _ : E3 => v) (0 : E3 → ℝ) := by
  refine ⟨continuous_const.locallyIntegrable, continuous_const.locallyIntegrable, fun φ hφ => ?_⟩
  have h1 : Integrable (fun x => fderiv ℝ φ x v) :=
    ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport (hφ.2.fderiv_apply ℝ v)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3)) (𝕜 := ℝ) (f := fun _ : E3 => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using h1) (by simpa using hφ.1.continuous.integrable_of_hasCompactSupport hφ.2)
    (fun x _ => differentiableAt_const _) (fun x _ => hφ.1.differentiable (by simp) x)
  simpa using h2

/-- A smooth deformation that is the identity outside a bounded set, with the field that it carries along. -/
theorem smooth_deformation_facts {B₀ : ℝ} (hB₀ : 0 < B₀) {X Y : E3 → E3} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (h₁ : Function.LeftInverse Y X)
    (h₂ : Function.RightInverse Y X) (h₃ : ∃ R : ℝ, ∀ a, R ≤ ‖a‖ → X a = a) {B : E3 → E3}
    (hB : ∀ a, B (X a) = ((fderiv ℝ X a).det)⁻¹ • fderiv ℝ X a (B₀ • ez)) :
    IsDeformation X Y ∧ (∀ a, 0 < (fderiv ℝ X a).det) ∧ IsRegularField B ∧ MemLp (fun x => B x - B₀ • ez) 2 volume := by
  obtain ⟨R, hR⟩ := h₃
  have hRY : ∀ y, R ≤ ‖y‖ → Y y = y := fun y hy => by
    have := h₁ y; rwa [hR y hy] at this
  have hdp := det_pos_of_far hX hY h₁ hR
  have hdef : IsDeformation X Y := ⟨lipschitz_of_eq_id hX hR, lipschitz_of_eq_id hY hRY, h₁, h₂, Eventually.of_forall hdp⟩
  have hBeq : B = fun x => ((fderiv ℝ X (Y x)).det)⁻¹ • fderiv ℝ X (Y x) (B₀ • ez) := by
    funext x
    have := hB (Y x)
    rwa [h₂ x] at this
  have hfd : ContDiff ℝ ∞ (fun x => fderiv ℝ X (Y x)) := (hX.fderiv_right (by simp)).comp hY
  have hBs : ContDiff ℝ ∞ B := by
    rw [hBeq]
    exact ((contDiff_det hfd).inv fun x => (hdp _).ne').smul (hfd.clm_apply contDiff_const)
  have hsupp : HasCompactSupport (fun x => B x - B₀ • ez) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun a ha => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at ha
    rw [hBeq]
    simp only [hRY a ha.le, fderiv_id_of_far hR ha]
    simp [ContinuousLinearMap.det]
  have hBd : ContDiff ℝ ∞ (fun x => B x - B₀ • ez) := hBs.sub contDiff_const
  refine ⟨hdef, hdp, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hBd.continuous
    refine ⟨C + ‖B₀ • ez‖, fun x => ?_⟩
    have h1 := norm_add_le (B x - B₀ • ez) (B₀ • ez)
    rw [sub_add_cancel] at h1
    linarith [hC x]
  · obtain ⟨C, hC⟩ := hBd.lipschitzWith_of_hasCompactSupport hsupp (by simp)
    refine ⟨C, ?_⟩
    have := hC.add (LipschitzWith.const (B₀ • ez : E3))
    simpa using this
  · have h1 := (prove_proposition_frozen (G := 1) hdef (ρ₀ := 0) (ρ := 0) (B₀ := fun _ => B₀ • ez) (B := B)
      (continuous_const.locallyIntegrable) (continuous_const.locallyIntegrable)
      (Eventually.of_forall fun a => by simp) (Eventually.of_forall hB)).1 (fun _ => 1) (fun _ => 1) (Eventually.of_forall fun a => rfl)
    have h2 : IsLoading 1 0 (fun _ : E3 => B₀ • ez) (fun _ => 1) := by
      refine ⟨memLp_top_const 1, ?_⟩
      have h4 := hasWeakDiv_const (B₀ • ez)
      have h5 : (fun x : E3 => 4 * Real.pi * 1 * (0 : E3 → ℝ) x) = 0 := by funext x; simp
      rw [h5]; simpa only [one_smul] using h4
    have h3 := (h1.1.1 h2).div_eq
    have h5 : (fun x : E3 => 4 * Real.pi * 1 * (0 : E3 → ℝ) x) = 0 := by funext x; simp
    rw [h5] at h3; simpa only [one_smul] using h3
  · exact hBd.continuous.memLp_of_hasCompactSupport hsupp

/-- The mass per flux of the line that comes from the vertical line over `ξ`, as an integral over the height. -/
theorem massPerFlux_vertical {B₀ : ℝ} (hB₀ : 0 < B₀) {X Y : E3 → E3} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (h₁ : Function.LeftInverse Y X)
    (h₂ : Function.RightInverse Y X) (h₃ : ∃ R : ℝ, ∀ a, R ≤ ‖a‖ → X a = a) {B : E3 → E3}
    (hB : ∀ a, B (X a) = ((fderiv ℝ X a).det)⁻¹ • fderiv ℝ X a (B₀ • ez)) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (ξ : E2) (z : ℝ) :
    massPerFlux ρ Ψ (X (overPoint ξ z)) =
      ENNReal.ofReal B₀⁻¹ * ∫⁻ ζ, ENNReal.ofReal (ρ (X (overPoint ξ ζ)) * (fderiv ℝ X (overPoint ξ ζ)).det) := by
  obtain ⟨R, hR⟩ := h₃
  have hdp := det_pos_of_far hX hY h₁ hR
  have hdc : Continuous fun a => (fderiv ℝ X a).det := (contDiff_det (hX.fderiv_right (by simp))).continuous
  -- the determinant is bounded
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ a, (fderiv ℝ X a).det ≤ C := by
    have hs : HasCompactSupport fun a => (fderiv ℝ X a).det - 1 := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun a ha => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at ha
      rw [fderiv_id_of_far hR ha]; simp [ContinuousLinearMap.det]
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (hdc.sub continuous_const)
    refine ⟨|C| + 1, by positivity, fun a => ?_⟩
    have h1 := (le_abs_self _).trans (hC a)
    linarith [le_abs_self C]
  set p : ℝ → E3 := fun s => Y (Ψ s (X (overPoint ξ z))) with hp
  have hXp : ∀ s, X (p s) = Ψ s (X (overPoint ξ z)) := fun s => h₂ _
  have hp' : ∀ s, HasDerivAt p (((fderiv ℝ X (p s)).det)⁻¹ • (B₀ • ez)) s := by
    intro s
    have h1 := (hY.differentiable (by simp) (Ψ s (X (overPoint ξ z)))).hasFDerivAt.comp_hasDerivAt s (hΨ.deriv s (X (overPoint ξ z)))
    refine h1.congr_deriv ?_
    rw [← hXp s, hB, map_smul]
    have h2 := DFunLike.congr_fun (inverse_comp hX hY h₁ (p s)) (B₀ • ez)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
    rw [h2]
  have hpi : ∀ i s, HasDerivAt (fun s => p s i) (((fderiv ℝ X (p s)).det)⁻¹ * (B₀ * ez i)) s := by
    intro i s
    exact ((dcoord i).hasFDerivAt.comp_hasDerivAt s (hp' s)).congr_deriv (by simp)
  have hp0 : p 0 = overPoint ξ z := by simp only [hp, hΨ.zero]; exact h₁ _
  have hc0 : ∀ s, p s 0 = ξ 0 := by
    intro s
    have h1 : ∀ s, HasDerivAt (fun s => p s 0) 0 s := fun s => (hpi 0 s).congr_deriv (by simp [ez])
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) s 0
    rw [hp0] at h2; simpa [overPoint] using h2
  have hc1 : ∀ s, p s 1 = ξ 1 := by
    intro s
    have h1 : ∀ s, HasDerivAt (fun s => p s 1) 0 s := fun s => (hpi 1 s).congr_deriv (by simp [ez])
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) s 0
    rw [hp0] at h2; simpa [overPoint] using h2
  have hpo : ∀ s, p s = overPoint ξ (p s 2) := fun s =>
    e3_ext (by rw [hc0]; simp [overPoint]) (by rw [hc1]; simp [overPoint]) (by simp [overPoint])
  have hd2 : ∀ s, HasDerivAt (fun s => p s 2) (B₀ / (fderiv ℝ X (p s)).det) s := fun s =>
    (hpi 2 s).congr_deriv (by simp [ez, div_eq_inv_mul])
  have hpos : ∀ s, 0 < B₀ / (fderiv ℝ X (p s)).det := fun s => div_pos hB₀ (hdp _)
  have hmono : StrictMono fun s => p s 2 := strictMono_of_deriv_pos fun s => by rw [(hd2 s).deriv]; exact hpos s
  have hsurj : range (fun s => p s 2) = univ := by
    rw [eq_univ_iff_forall]
    intro t
    have hcp : 0 < B₀ / C := div_pos hB₀ hC0
    have hm : Monotone fun s => p s 2 - B₀ / C * s := by
      have h1 : ∀ s, HasDerivAt (fun s => p s 2 - B₀ / C * s) (B₀ / (fderiv ℝ X (p s)).det - B₀ / C) s := fun s =>
        (hd2 s).sub (((hasDerivAt_id s).const_mul (B₀ / C)).congr_deriv (mul_one _))
      apply monotone_of_deriv_nonneg (fun s => (h1 s).differentiableAt)
      intro s
      rw [(h1 s).deriv, sub_nonneg]
      exact div_le_div_of_nonneg_left hB₀.le (hdp _) (hC _)
    have hcont : Continuous fun s => p s 2 := continuous_iff_continuousAt.2 fun s => (hd2 s).continuousAt
    have hkey : B₀ / C * ((t - p 0 2) / (B₀ / C)) = t - p 0 2 := mul_div_cancel₀ _ hcp.ne'
    apply mem_range_of_exists_le_of_exists_ge hcont
    · refine ⟨min 0 ((t - p 0 2) / (B₀ / C)), ?_⟩
      have h1 := hm (min_le_left 0 ((t - p 0 2) / (B₀ / C)))
      have h2 : B₀ / C * min 0 ((t - p 0 2) / (B₀ / C)) ≤ t - p 0 2 := by
        rw [← hkey]; exact mul_le_mul_of_nonneg_left (by rw [hkey]; exact min_le_right _ _) hcp.le
      simp only [mul_zero, sub_zero] at h1
      linarith
    · refine ⟨max 0 ((t - p 0 2) / (B₀ / C)), ?_⟩
      have h1 := hm (le_max_left 0 ((t - p 0 2) / (B₀ / C)))
      have h2 : t - p 0 2 ≤ B₀ / C * max 0 ((t - p 0 2) / (B₀ / C)) := by
        rw [← hkey]; exact mul_le_mul_of_nonneg_left (by rw [hkey]; exact le_max_right _ _) hcp.le
      simp only [mul_zero, sub_zero] at h1
      linarith
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun s _ => (hd2 s).hasDerivWithinAt) hmono.injective.injOn
    (fun ζ => ENNReal.ofReal (ρ (X (overPoint ξ ζ)) * (fderiv ℝ X (overPoint ξ ζ)).det))
  rw [image_univ, hsurj, Measure.restrict_univ] at hsub
  rw [hsub, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, massPerFlux]
  refine lintegral_congr fun s => ?_
  rw [← hpo s, hXp s, abs_of_pos (hpos s), ← ENNReal.ofReal_mul (hpos s).le, ← ENNReal.ofReal_mul (inv_pos.2 hB₀).le]
  congr 1
  have := (hdp (p s)).ne'
  field_simp

theorem lintegral_overPoint (f : E3 → ℝ≥0∞) (hf : AEMeasurable f volume) : ∫⁻ x, f x = ∫⁻ ξ : E2, ∫⁻ z, f (overPoint ξ z) := by
  rw [← measurePreserving_planeEquiv.lintegral_comp_emb planeEquiv.measurableEmbedding]
  have h := lintegral_prod _ (hf.comp_quasiMeasurePreserving measurePreserving_planeEquiv.quasiMeasurePreserving)
  simp only [Function.comp, planeEquiv_apply] at h
  simp only [planeEquiv_apply]
  exact h

/-- All states of the class `𝒞(m)` have the same mass. -/
theorem loadClass_mass {B₀ : ℝ} (hB₀ : 0 < B₀) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ) (hm : Integrable m) {ρ : E3 → ℝ} {B : E3 → E3}
    (h : InLoadClass B₀ m ρ B) : ∫ x, ρ x = B₀ * ∫ ξ, m ξ := by
  obtain ⟨hρ, X, Y, hX, hY, h₁, h₂, h₃, hB, Ψ, hΨ, hload⟩ := h
  obtain ⟨hdef, hdp, -, -⟩ := smooth_deformation_facts hB₀ hX hY h₁ h₂ h₃ hB
  have hint := (deformation_integral hdef ρ).1.1 hρ.integrable
  have e1 : ∫⁻ x, ENNReal.ofReal (ρ x) = ∫⁻ a, ENNReal.ofReal (ρ (X a) * (fderiv ℝ X a).det) := by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
      (fun a _ => (hX.differentiable (by simp) a).hasFDerivAt.hasFDerivWithinAt) h₁.injective.injOn (fun x => ENNReal.ofReal (ρ x))
    rw [image_univ, h₂.surjective.range_eq, Measure.restrict_univ] at h1
    rw [h1]
    refine lintegral_congr fun a => ?_
    rw [abs_of_pos (hdp a), ← ENNReal.ofReal_mul (hdp a).le, mul_comm]
  have hae : AEMeasurable (fun a => ENNReal.ofReal (ρ (X a) * (fderiv ℝ X a).det)) := by
    have := hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    simpa only [smul_eq_mul, mul_comm] using this
  have hB' : ENNReal.ofReal B₀ * ENNReal.ofReal B₀⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hB₀.le, mul_inv_cancel₀ hB₀.ne', ENNReal.ofReal_one]
  have e2 : ∫⁻ a, ENNReal.ofReal (ρ (X a) * (fderiv ℝ X a).det) = ∫⁻ ξ : E2, ENNReal.ofReal B₀ * ENNReal.ofReal (m ξ) := by
    rw [lintegral_overPoint _ hae]
    refine lintegral_congr_ae ?_
    filter_upwards [hload] with ξ hξ
    rw [← hξ, massPerFlux_vertical hB₀ hX hY h₁ h₂ h₃ hB hΨ hρ.nonneg ξ 0, ← mul_assoc, hB', one_mul]
  have e3 : ENNReal.ofReal (∫ x, ρ x) = ENNReal.ofReal (B₀ * ∫ ξ, m ξ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hρ.integrable (Eventually.of_forall hρ.nonneg), e1, e2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hB₀.le,
      ofReal_integral_eq_lintegral_ofReal hm (Eventually.of_forall hm₀)]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hρ.nonneg) (mul_nonneg hB₀.le (integral_nonneg hm₀))).1 e3

/-- If no line carries more than `k`, there is a loading function with `|h| ≤ 2 π G k`. -/
theorem loadClass_loading {G B₀ k : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) {m : E2 → ℝ} (hk : ∀ᵐ ξ, m ξ ≤ k) (hk₀ : 0 ≤ k) {ρ : E3 → ℝ} {B : E3 → E3}
    (h : InLoadClass B₀ m ρ B) :
    MemLp (fun x => B x - B₀ • ez) 2 volume ∧ ∃ h' : E3 → ℝ, IsLoading G ρ B h' ∧ ∀ᵐ x, |h' x| ≤ 2 * Real.pi * G * k := by
  obtain ⟨hρ, X, Y, hX, hY, h₁, h₂, h₃, hB, Ψ, hΨ, hload⟩ := h
  obtain ⟨hdef, hdp, hreg, hL2⟩ := smooth_deformation_facts hB₀ hX hY h₁ h₂ h₃ hB
  refine ⟨hL2, ?_⟩
  have hae : ∀ᵐ x, massPerFlux ρ Ψ x ≤ ENNReal.ofReal k := by
    rw [deformation_ae hdef]
    have h1 : ∀ᵐ ξ : E2, massPerFlux ρ Ψ (X (overPoint ξ 0)) ≤ ENNReal.ofReal k := by
      filter_upwards [hload, hk] with ξ h2 h3
      rw [h2]; exact ENNReal.ofReal_le_ofReal h3
    have h2 : ∀ᵐ p : E2 × ℝ, massPerFlux ρ Ψ (X (overPoint p.1 0)) ≤ ENNReal.ofReal k :=
      Measure.quasiMeasurePreserving_fst.ae h1
    have h3 : ∀ᵐ a : E3, massPerFlux ρ Ψ (X (overPoint (planeEquiv.symm a).1 0)) ≤ ENNReal.ofReal k :=
      (measurePreserving_planeEquiv.symm _).quasiMeasurePreserving.ae h2
    filter_upwards [h3] with a ha
    have h4 : a = overPoint (planeEquiv.symm a).1 (planeEquiv.symm a).2 := by
      rw [← planeEquiv_apply, MeasurableEquiv.apply_symm_apply]
    rw [h4, massPerFlux_vertical hB₀ hX hY h₁ h₂ h₃ hB hΨ hρ.nonneg,
      ← massPerFlux_vertical hB₀ hX hY h₁ h₂ h₃ hB hΨ hρ.nonneg _ 0]
    exact ha
  have hsup : essSup (massPerFlux ρ Ψ) volume ≤ ENNReal.ofReal k := essSup_le_of_ae_le _ hae
  obtain ⟨h', hh', -, hh2, -⟩ := (prove_lemma_loading hG hreg hΨ hρ.nonneg hρ.integrable).2.2 (hsup.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨h', hh', ?_⟩
  filter_upwards [hh2, hae] with x hx1 hx2
  have h5 := hx1.trans (mul_le_mul_right hx2 _)
  have hG2 : 0 ≤ 2 * Real.pi * G := by positivity
  rw [← ENNReal.ofReal_mul hG2] at h5
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hG2 hk₀)).1 h5


end MagneticThreshold

end
