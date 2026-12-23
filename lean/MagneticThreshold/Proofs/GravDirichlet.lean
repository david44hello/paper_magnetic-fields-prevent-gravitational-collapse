/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DirichletBasic
public import MagneticThreshold.Proofs.GravWeak
public import MagneticThreshold.Proofs.SmoothPot

/-! # The potential of a density in L^(6/5) -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private theorem contDiff_one_of_infty {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ 1 φ :=
  hφ.of_le <| by
    first
    | (rw [← WithTop.coe_one]; exact WithTop.coe_le_coe.mpr le_top)
    | exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
    | exact le_top
    | simp
    | decide

private theorem integrable_indicator_const_of_isCompact {s : Set E3} (hs : IsCompact s) (c : ℝ) :
    Integrable (s.indicator (fun _ : E3 => c)) volume := by
  haveI : IsFiniteMeasure (volume.restrict s) := ⟨by simp [hs.measure_lt_top]⟩
  exact (integrable_indicator_iff hs.isClosed.measurableSet).mpr (integrable_const c)

private theorem memLp_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : E3 → E} (hf : Continuous f) (hs : HasCompactSupport f) (p : ℝ≥0∞) :
    MemLp f p volume := by
  have hK : IsCompact (tsupport f) := hs
  have hKm : MeasurableSet (tsupport f) := hK.isClosed.measurableSet
  haveI : IsFiniteMeasure (volume.restrict (tsupport f)) := ⟨by simp [hK.measure_lt_top]⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hind : MemLp ((tsupport f).indicator (fun _ : E3 => max C 0)) p volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr (memLp_const (max C 0))
  refine hind.mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ tsupport f
  · simp only [indicator_of_mem hx, Real.norm_of_nonneg (le_max_right C 0)]
    exact (hC x hx).trans (le_max_left C 0)
  · have h0 : f x = 0 := by by_contra h; exact hx (subset_tsupport f h)
    simp [h0, hx]

private theorem locallyIntegrable_inner_const {f : E3 → E3} (hf : LocallyIntegrable f volume) (u : E3) :
    LocallyIntegrable (fun x => ⟪f x, u⟫) volume := by
  intro x
  obtain ⟨s, hs, hint⟩ := hf x
  refine ⟨s, hs, (hint.norm.mul_const ‖u‖).mono'
    (hint.aestronglyMeasurable.inner aestronglyMeasurable_const) (ae_of_all _ fun y => ?_)⟩
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (f y) u

private theorem inv_norm_closedBall_integrable :
    Integrable ((Metric.closedBall (0 : E3) 1).indicator fun z => ‖z‖⁻¹) volume := by
  let ρ₀ : E3 → ℝ := (Metric.closedBall (0 : E3) 2).indicator (fun _ => (1 : ℝ))
  have hρ₀ : Integrable ρ₀ volume :=
    integrable_indicator_const_of_isCompact (isCompact_closedBall (0 : E3) 2) 1
  have ⟨x₀, hx₀_ball, hx₀_int⟩ :
      ∃ x₀ ∈ Metric.ball (0 : E3) 1, Integrable fun y => ρ₀ y / ‖x₀ - y‖ := by
    by_contra h
    push_neg at h
    have hzero : volume (Metric.ball (0 : E3) 1) = 0 :=
      measure_mono_null h (grav_integrable 1 hρ₀).1
    exact (Metric.measure_ball_pos volume (0 : E3) zero_lt_one).ne' hzero
  have hshift : Integrable (fun z => ρ₀ (x₀ - z) / ‖x₀ - (x₀ - z)‖) volume :=
    hx₀_int.comp_sub_left x₀
  have hmeas : AEStronglyMeasurable ((Metric.closedBall (0 : E3) 1).indicator fun z => ‖z‖⁻¹) volume :=
    (continuous_norm.measurable.inv.indicator measurableSet_closedBall).aestronglyMeasurable
  refine hshift.mono' hmeas (ae_of_all _ fun z => ?_)
  rw [sub_sub_cancel]
  by_cases hz : z ∈ Metric.closedBall (0 : E3) 1
  · have hmem2 : x₀ - z ∈ Metric.closedBall (0 : E3) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx₀ : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀_ball
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      calc ‖x₀ - z‖ ≤ ‖x₀‖ + ‖z‖ := norm_sub_le x₀ z
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    simp only [indicator_of_mem hz, ρ₀, indicator_of_mem hmem2, one_div, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), le_refl]
  · have hnn : 0 ≤ ρ₀ (x₀ - z) / ‖z‖ := by
      apply div_nonneg _ (norm_nonneg z)
      by_cases h2 : x₀ - z ∈ Metric.closedBall (0 : E3) 2 <;> simp [ρ₀, h2]
    simp [hz, hnn]

private theorem newtonPot_fubini {ρ θ : E3 → ℝ} (hρ₁ : Integrable ρ) (hθ : IsTest θ) :
    ∫ y, ρ y * newtonPot θ y = ∫ x, θ x * newtonPot ρ x := by
  have hball := inv_norm_closedBall_integrable
  have hK : IsCompact (tsupport θ) := hθ.2
  have hK_ind : Integrable ((tsupport θ).indicator (fun _ : E3 => (1 : ℝ))) volume :=
    integrable_indicator_const_of_isCompact hK 1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hθ.1.continuous.continuousOn
  set M : ℝ := max C 0
  have hM_nn : 0 ≤ M := le_max_right C 0
  have hθ_le : ∀ x ∈ tsupport θ, |θ x| ≤ M := fun x hx => by
    rw [← Real.norm_eq_abs]; exact (hC x hx).trans (le_max_left C 0)
  have hball_eq : ∀ y : E3,
      ((Metric.closedBall y 1).indicator fun x => ‖y - x‖⁻¹) =
      (fun x => ((Metric.closedBall (0 : E3) 1).indicator fun z => ‖z‖⁻¹) (y - x)) := by
    intro y; ext x
    have hmem : x ∈ Metric.closedBall y 1 ↔ y - x ∈ Metric.closedBall (0 : E3) 1 := by
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_zero_right, norm_sub_rev]
    by_cases h : x ∈ Metric.closedBall y 1
    · simp [h, hmem.mp h]
    · simp [h, mt hmem.mpr h]
  have hball_y : ∀ y : E3, Integrable ((Metric.closedBall y 1).indicator fun x => ‖y - x‖⁻¹) volume := by
    intro y; rw [hball_eq y]; exact hball.comp_sub_left y
  let I₁ : ℝ := ∫ z, (Metric.closedBall (0 : E3) 1).indicator (fun z => ‖z‖⁻¹) z
  let I₂ : ℝ := ∫ x, (tsupport θ).indicator (fun _ : E3 => (1 : ℝ)) x
  let g : E3 → E3 → ℝ := fun y x =>
    M * ((Metric.closedBall y 1).indicator (fun x => ‖y - x‖⁻¹) x +
      (tsupport θ).indicator (fun _ : E3 => (1 : ℝ)) x)
  have hg_int : ∀ y : E3, Integrable (g y) volume := fun y =>
    ((hball_y y).add hK_ind).const_mul M
  have hg_integral : ∀ y : E3, ∫ x, g y x = M * (I₁ + I₂) := fun y => by
    simp only [g]
    rw [integral_const_mul, integral_add (hball_y y) hK_ind]
    simp_rw [hball_eq y]
    rw [integral_sub_left_eq_self _ volume y]
  have hpt : ∀ y x : E3, ‖ρ y * (θ x / ‖y - x‖)‖ ≤ |ρ y| * g y x := by
    intro y x
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hx : x ∈ tsupport θ
    · by_cases h1 : ‖y - x‖ ≤ 1
      · have hxb : x ∈ Metric.closedBall y 1 := by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1
        simp only [g, indicator_of_mem hxb, indicator_of_mem hx, div_eq_mul_inv]
        calc |θ x| * ‖y - x‖⁻¹ ≤ M * ‖y - x‖⁻¹ :=
              mul_le_mul_of_nonneg_right (hθ_le x hx) (inv_nonneg.mpr (norm_nonneg _))
          _ ≤ M * (‖y - x‖⁻¹ + 1) := mul_le_mul_of_nonneg_left (by linarith) hM_nn
      · push_neg at h1
        have hxb : x ∉ Metric.closedBall y 1 := by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact not_le.mpr h1
        simp [g, hxb, hx, div_eq_mul_inv]
        have hinv : ‖y - x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
        calc |θ x| * ‖y - x‖⁻¹ ≤ M * 1 :=
              mul_le_mul (hθ_le x hx) hinv (inv_nonneg.mpr (norm_nonneg _)) hM_nn
          _ = M := mul_one M
    · have h0 : θ x = 0 := by by_contra h; exact hx (subset_tsupport θ h)
      simp only [h0, abs_zero, zero_div]
      refine mul_nonneg hM_nn (add_nonneg ?_ ?_)
      · by_cases hxb : x ∈ Metric.closedBall y 1 <;> simp [hxb, inv_nonneg.mpr (norm_nonneg _)]
      · simp [hx]
  let F : E3 → E3 → ℝ := fun y x => ρ y * (θ x / ‖y - x‖)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : E3 × E3 => ρ p.1) (volume.prod volume) :=
      hρ₁.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable (fun p : E3 × E3 => θ p.2) (volume.prod volume) :=
      (hθ.1.continuous.comp continuous_snd).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : E3 × E3 => ‖p.1 - p.2‖⁻¹) (volume.prod volume) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.inv).aestronglyMeasurable
    have hEq : Function.uncurry F = fun p : E3 × E3 => ρ p.1 * (θ p.2 * ‖p.1 - p.2‖⁻¹) := by
      ext ⟨y, x⟩; simp [F, div_eq_mul_inv]
    rw [hEq]
    exact h1.mul (h2.mul h3)
  have hF_y : ∀ y : E3, Integrable (F y) volume := by
    intro y
    have hm : AEStronglyMeasurable (F y) volume := by
      have h2 : AEStronglyMeasurable θ volume := hθ.1.continuous.aestronglyMeasurable
      have h3 : AEStronglyMeasurable (fun x : E3 => ‖y - x‖⁻¹) volume :=
        ((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable
      have hEq : F y = fun x => ρ y * (θ x * ‖y - x‖⁻¹) := by ext x; simp [F, div_eq_mul_inv]
      rw [hEq]
      exact aestronglyMeasurable_const.mul (h2.mul h3)
    exact ((hg_int y).const_mul |ρ y|).mono' hm (ae_of_all _ (hpt y))
  have hF_prod : Integrable (Function.uncurry F) (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ hF_y, ?_⟩
    have hdom : Integrable (fun y => |ρ y| * (M * (I₁ + I₂))) volume := by
      simpa only [Real.norm_eq_abs] using hρ₁.norm.mul_const (M * (I₁ + I₂))
    refine hdom.mono' hF_meas.norm.integral_prod_right' (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    calc ∫ x, ‖F y x‖ ≤ ∫ x, |ρ y| * g y x :=
          integral_mono (hF_y y).norm ((hg_int y).const_mul |ρ y|) (hpt y)
      _ = |ρ y| * (M * (I₁ + I₂)) := by rw [integral_const_mul, hg_integral y]
  calc ∫ y, ρ y * newtonPot θ y
      = ∫ y, ∫ x, F y x := by
        congr 1; ext y; simp only [newtonPot, F, integral_const_mul]
    _ = ∫ x, ∫ y, F y x := integral_integral_swap hF_prod
    _ = ∫ x, θ x * newtonPot ρ x := by
        congr 1; ext x
        simp only [newtonPot, ← integral_const_mul]
        congr 1; ext y
        simp only [F]
        rw [norm_sub_rev y x]
        ring

private theorem integral_fderiv_eq_zero {g : E3 → ℝ} (hg : IsTest g) (u : E3) :
    ∫ x, fderiv ℝ g x u = 0 := by
  have hg1 : ContDiff ℝ 1 g := contDiff_one_of_infty hg.1
  have hg_int : Integrable g volume := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have hK : IsCompact (tsupport g) := hg.2
  let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n => by positivity
  have ht_le : ∀ n, t n ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht0 : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos n)]
    have h1 : ε⁻¹ < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have h2 : (1 : ℝ) < ((n : ℝ) + 1) * ε := by
      calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
        _ < ((n : ℝ) + 1) * ε := mul_lt_mul_of_pos_right h1 hε
    calc t n = t n * 1 := (mul_one _).symm
      _ < t n * (((n : ℝ) + 1) * ε) := mul_lt_mul_of_pos_left h2 (ht_pos n)
      _ = ε := by dsimp [t]; field_simp
  have ht_ne : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0
      (Eventually.of_forall fun n => (ht_pos n).ne')
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  set R₀ : ℝ := max R 0 + ‖u‖
  have hB_compact : IsCompact (Metric.closedBall (0 : E3) (R₀ + ‖u‖)) := isCompact_closedBall 0 _
  obtain ⟨M, hM⟩ :=
    hB_compact.exists_bound_of_continuousOn (hg1.continuous_fderiv (by simp)).continuousOn
  set M₀ : ℝ := max M 0
  let bound : E3 → ℝ := (Metric.closedBall (0 : E3) R₀).indicator (fun _ => M₀ * ‖u‖)
  have hbound_int : Integrable bound volume :=
    integrable_indicator_const_of_isCompact (isCompact_closedBall (0 : E3) R₀) (M₀ * ‖u‖)
  let F : ℕ → E3 → ℝ := fun n x => (t n)⁻¹ * (g (x + t n • u) - g x)
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
    (continuous_const.mul
      ((hg.1.continuous.comp (continuous_id.add continuous_const)).sub hg.1.continuous)).aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ x, ‖F n x‖ ≤ bound x := fun n => ae_of_all _ fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : E3) R₀
    · have hxB : x ∈ Metric.closedBall (0 : E3) (R₀ + ‖u‖) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        linarith [norm_nonneg u]
      have hx'B : x + t n • u ∈ Metric.closedBall (0 : E3) (R₀ + ‖u‖) := by
        rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
        calc ‖x + t n • u‖ ≤ ‖x‖ + ‖t n • u‖ := norm_add_le _ _
          _ = ‖x‖ + t n * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
          _ ≤ R₀ + 1 * ‖u‖ := add_le_add hx (mul_le_mul_of_nonneg_right (ht_le n) (norm_nonneg u))
          _ = R₀ + ‖u‖ := by ring
      have hmv := (convex_closedBall (0 : E3) (R₀ + ‖u‖)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hg1.differentiable (by simp) y)
        (fun y hy => (hM y hy).trans (le_max_left M 0)) hxB hx'B
      simp only [F, bound, indicator_of_mem hx, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
      have hdiff : (x + t n • u) - x = t n • u := by abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (ht_pos n).le] at hmv
      calc (t n)⁻¹ * ‖g (x + t n • u) - g x‖
          ≤ (t n)⁻¹ * (M₀ * (t n * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (ht_pos n).le)
        _ = M₀ * ‖u‖ := by have := (ht_pos n).ne'; field_simp
    · have hxgt : R₀ < ‖x‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
      have hgx : g x = 0 := by
        by_contra hne
        have h1 : ‖x‖ ≤ R := by
          have := hR (subset_tsupport g hne)
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        have : R ≤ R₀ := le_trans (le_max_left R 0) (by linarith [norm_nonneg u])
        linarith
      have hgx' : g (x + t n • u) = 0 := by
        by_contra hne
        have h1 : ‖x + t n • u‖ ≤ R := by
          have := hR (subset_tsupport g hne)
          simpa [Metric.mem_closedBall, dist_zero_right] using this
        have h2 : ‖x‖ ≤ ‖x + t n • u‖ + t n * ‖u‖ := by
          calc ‖x‖ = ‖(x + t n • u) - t n • u‖ := by rw [add_sub_cancel_right]
            _ ≤ ‖x + t n • u‖ + ‖t n • u‖ := norm_sub_le _ _
            _ = ‖x + t n • u‖ + t n * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
        have h3 : t n * ‖u‖ ≤ ‖u‖ := by
          simpa using mul_le_mul_of_nonneg_right (ht_le n) (norm_nonneg u)
        have : R ≤ max R 0 := le_max_left R 0
        linarith
      simp [F, bound, hx, hgx, hgx']
  have hF_lim : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (fderiv ℝ g x u)) := ae_of_all _ fun x => by
    have hline : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hcomp : HasDerivAt (fun s : ℝ => g (x + s • u)) (fderiv ℝ g x u) 0 := by
      have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • u) := by
        simpa using (hg1.differentiable (by simp) x).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).comp ht_ne
    simpa [F, Function.comp_def, smul_eq_mul] using hsl
  have hF_zero : ∀ n, ∫ x, F n x = 0 := fun n => by
    simp only [F]
    rw [integral_const_mul, integral_sub (hg_int.comp_add_right (t n • u)) hg_int,
      integral_add_right_eq_self g (t n • u), sub_self, mul_zero]
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  simp_rw [hF_zero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private theorem hasCompactSupport_fderiv_apply {ψ : E3 → ℝ} (hψ : IsTest ψ) (u : E3) :
    HasCompactSupport (fun x => fderiv ℝ ψ x u) :=
  HasCompactSupport.of_support_subset_isCompact hψ.2 fun x hx => by
    by_contra hnx
    have h0 : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hnx) fun y hy => by
        by_contra hne; exact hy (subset_closure hne)
    have hfd0 : fderiv ℝ ψ x = 0 := by
      rw [h0.fderiv_eq]
      simp
    exact hx (by simp [hfd0])

private theorem hasWeakDiv_smul_const {ψ : E3 → ℝ} (hψ : IsTest ψ) (u : E3) :
    HasWeakDiv (fun x => ψ x • u) (fun x => fderiv ℝ ψ x u) := by
  have hψ1 : ContDiff ℝ 1 ψ := contDiff_one_of_infty hψ.1
  refine ⟨(hψ.1.continuous.smul continuous_const).locallyIntegrable,
    ((hψ1.continuous_fderiv (by simp)).clm_apply continuous_const).locallyIntegrable, ?_⟩
  intro η hη
  have hη1 : ContDiff ℝ 1 η := contDiff_one_of_infty hη.1
  have hg : IsTest (fun x => ψ x * η x) :=
    ⟨hψ.1.mul hη.1, HasCompactSupport.of_support_subset_isCompact hψ.2 fun x hx =>
      subset_tsupport ψ fun h0 => hx (by simp [h0])⟩
  have hzero := integral_fderiv_eq_zero hg u
  have hfd : ∀ x, fderiv ℝ (fun y => ψ y * η y) x u = fderiv ℝ η x (ψ x • u) + fderiv ℝ ψ x u * η x := by
    intro x
    have hmul : HasFDerivAt (fun y => ψ y * η y) (ψ x • fderiv ℝ η x + η x • fderiv ℝ ψ x) x :=
      (hψ1.differentiable (by simp) x).hasFDerivAt.mul (hη1.differentiable (by simp) x).hasFDerivAt
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, map_smul]
    ring
  have h1_int : Integrable (fun x => fderiv ℝ η x (ψ x • u)) volume := by
    have hcont : Continuous (fun x => fderiv ℝ η x (ψ x • u)) :=
      (hη1.continuous_fderiv (by simp)).clm_apply (hψ.1.continuous.smul continuous_const)
    have hsupp : HasCompactSupport (fun x => fderiv ℝ η x (ψ x • u)) :=
      HasCompactSupport.of_support_subset_isCompact hψ.2 fun x hx =>
        subset_tsupport ψ fun h0 => hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have h2_int : Integrable (fun x => fderiv ℝ ψ x u * η x) volume := by
    have hcont : Continuous (fun x => fderiv ℝ ψ x u * η x) :=
      ((hψ1.continuous_fderiv (by simp)).clm_apply continuous_const).mul hη.1.continuous
    have hsupp : HasCompactSupport (fun x => fderiv ℝ ψ x u * η x) :=
      HasCompactSupport.of_support_subset_isCompact hη.2 fun x hx =>
        subset_tsupport η fun h0 => hx (by simp [h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  simp_rw [hfd] at hzero
  rw [integral_add h1_int h2_int] at hzero
  linarith

private theorem HasDirichletGrad.const_smul {v : E3 → ℝ} {V : E3 → E3}
    (hv : HasDirichletGrad v V) (c : ℝ) :
    HasDirichletGrad (fun x => c * v x) (fun x => c • V x) := by
  obtain ⟨φ, hφ, hφ6, hφ2⟩ := hv
  refine ⟨fun n x => c * φ n x, fun n => ?_, ?_, ?_⟩
  · refine ⟨contDiff_const.mul (hφ n).1, ?_⟩
    exact HasCompactSupport.of_support_subset_isCompact (hφ n).2 fun x hx =>
      subset_tsupport (φ n) fun h0 => hx (by simp [h0])
  · have hsub : ∀ n, (fun x => c * φ n x - c * v x) = c • (fun x => φ n x - v x) := fun n => by
      ext x; simp [mul_sub]
    simp_rw [hsub, eLpNorm_const_smul]
    rw [show (0 : ℝ≥0∞) = ‖c‖ₑ * 0 by simp]
    exact ENNReal.Tendsto.const_mul hφ6 (by simp)
  · have hgrad : ∀ n, gradient (fun x => c * φ n x) = fun x => c • gradient (φ n) x := fun n => by
      funext x
      have hφ1 : ContDiff ℝ 1 (φ n) := contDiff_one_of_infty (hφ n).1
      have hfd : fderiv ℝ (fun y => c * φ n y) x = c • fderiv ℝ (φ n) x := by
        first
        | (have h := ((hφ1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv;
           have heq : c • φ n = fun y => c * φ n y := (by ext y; simp [smul_eq_mul]);
           rwa [heq] at h)
        | (have h := ((hφ1.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv;
           simpa [smul_eq_mul] using h)
        | (have h := ((hasFDerivAt_const c x).mul (hφ1.differentiable (by simp) x).hasFDerivAt).fderiv;
           rw [Pi.mul_def] at h;
           simpa using h)
        | (have h := ((hasFDerivAt_const c x).mul (hφ1.differentiable (by simp) x).hasFDerivAt).fderiv;
           have heq : (fun _ : E3 => c) * φ n = fun y => c * φ n y := (by ext y; simp);
           rw [heq] at h;
           simpa using h)
      rw [gradient, gradient, hfd, map_smulₛₗ]
      simp
    have hsub : ∀ n, (fun x => gradient (fun y => c * φ n y) x - c • V x) =
        c • (fun x => gradient (φ n) x - V x) := fun n => by
      funext x; rw [hgrad n]; simp [smul_sub]
    simp_rw [hsub, eLpNorm_const_smul]
    rw [show (0 : ℝ≥0∞) = ‖c‖ₑ * 0 by simp]
    exact ENNReal.Tendsto.const_mul hφ2 (by simp)

private theorem grav_dirichlet_one {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) :
    HasDirichletGrad (fun x => -gravPotential 1 ρ x) (gravField 1 ρ) := by
  obtain ⟨v, V, hv6, hV2, hvV, hVeq⟩ := exists_dirichlet_solution hρ₁ hρ
  have hVdiv : HasWeakDiv V (fun x => -(4 * Real.pi) * ρ x) := by
    refine ⟨hV2.locallyIntegrable (by norm_num), (hρ₁.const_mul _).locallyIntegrable, fun φ hφ => ?_⟩
    rw [hVeq φ hφ]
    have hmul : (fun x => -(4 * Real.pi) * ρ x * φ x) = fun x => -(4 * Real.pi) * (ρ x * φ x) := by
      ext x; ring
    rw [hmul, integral_const_mul]
    ring
  have hρ_scaled : MemLp (fun x => -(4 * Real.pi) * ρ x) (6 / 5) volume := by
    have h := hρ.const_smul (-(4 * Real.pi))
    have heq : (-(4 * Real.pi)) • ρ = fun x => -(4 * Real.pi) * ρ x := by
      ext x; simp [smul_eq_mul]
    rwa [heq] at h
  have hv_test : ∀ θ : E3 → ℝ, IsTest θ → ∫ x, θ x • v x = ∫ x, θ x • newtonPot ρ x := by
    intro θ hθ
    obtain ⟨hw_smooth, _, ⟨C, hw_decay⟩, hw_poisson⟩ := newtonPot_test hθ
    have hw1 : ContDiff ℝ 1 (newtonPot θ) := contDiff_one_of_infty hw_smooth
    have hwW : HasDirichletGrad (newtonPot θ) (gradient (newtonPot θ)) :=
      hasDirichletGrad_of_decay hw1 hw_decay
    have hw_meas : AEStronglyMeasurable (newtonPot θ) volume :=
      hw_smooth.continuous.aestronglyMeasurable
    have hW_cont : Continuous (gradient (newtonPot θ)) :=
      (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hw1.continuous_fderiv (by simp))
    have hW_meas : AEStronglyMeasurable (gradient (newtonPot θ)) volume :=
      hW_cont.aestronglyMeasurable
    obtain ⟨_, hW2⟩ := hwW.memLp hw_meas hW_meas
    have hθ_int : Integrable θ volume := hθ.1.continuous.integrable_of_hasCompactSupport hθ.2
    have hθ65 : MemLp θ (6 / 5) volume :=
      memLp_of_continuous_hasCompactSupport hθ.1.continuous hθ.2 (6 / 5)
    have hθ_scaled : MemLp (fun x => -(4 * Real.pi) * θ x) (6 / 5) volume := by
      have h := hθ65.const_smul (-(4 * Real.pi))
      have heq : (-(4 * Real.pi)) • θ = fun x => -(4 * Real.pi) * θ x := by
        ext x; simp [smul_eq_mul]
      rwa [heq] at h
    have hWdiv : HasWeakDiv (gradient (newtonPot θ)) (fun x => -(4 * Real.pi) * θ x) := by
      refine ⟨hW2.locallyIntegrable (by norm_num), (hθ_int.const_mul _).locallyIntegrable, fun ψ hψ => ?_⟩
      rw [hw_poisson ψ hψ]
      have hmul : (fun x => -(4 * Real.pi) * θ x * ψ x) = fun x => -(4 * Real.pi) * (θ x * ψ x) := by
        ext x; ring
      rw [hmul, integral_const_mul]
      ring
    have heq1 := (hvV.integral_eq hv6.aestronglyMeasurable hV2.aestronglyMeasurable
      hW2 hθ_scaled hWdiv).2.2
    have heq2 := (hwW.integral_eq hw_meas hW_meas hV2 hρ_scaled hVdiv).2.2
    have hcomm : ∫ x, ⟪gradient (newtonPot θ) x, V x⟫ = ∫ x, ⟪V x, gradient (newtonPot θ) x⟫ := by
      congr 1; ext x; exact real_inner_comm _ _
    have h4pi : 4 * Real.pi * ∫ x, θ x * v x = 4 * Real.pi * ∫ x, ρ x * newtonPot θ x := by
      have h1' : ∫ x, ⟪gradient (newtonPot θ) x, V x⟫ = 4 * Real.pi * ∫ x, θ x * v x := by
        rw [heq1]
        have hmul : (fun x => -(4 * Real.pi) * θ x * v x) = fun x => -(4 * Real.pi) * (θ x * v x) := by
          ext x; ring
        rw [hmul, integral_const_mul]; ring
      have h2' : ∫ x, ⟪V x, gradient (newtonPot θ) x⟫ = 4 * Real.pi * ∫ x, ρ x * newtonPot θ x := by
        rw [heq2]
        have hmul : (fun x => -(4 * Real.pi) * ρ x * newtonPot θ x) =
            fun x => -(4 * Real.pi) * (ρ x * newtonPot θ x) := by
          ext x; ring
        rw [hmul, integral_const_mul]; ring
      linarith
    have h4pi_ne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcancel : ∫ x, θ x * v x = ∫ x, ρ x * newtonPot θ x := mul_left_cancel₀ h4pi_ne h4pi
    simpa only [smul_eq_mul] using hcancel.trans (newtonPot_fubini hρ₁ hθ)
  have hpot_loc : LocallyIntegrable (newtonPot ρ) volume := by
    have hneg : newtonPot ρ = fun x => -gravPotential 1 ρ x := by
      ext x; simp [gravPotential, newtonPot]
    rw [hneg]
    exact (grav_integrable 1 hρ₁).2.2.1.neg
  have hv_loc : LocallyIntegrable v volume := hv6.locallyIntegrable (by norm_num)
  have hv_eq : v =ᵐ[volume] newtonPot ρ := by
    first
    | exact ae_eq_of_integral_contDiff_smul_eq hv_loc hpot_loc fun θ h1 h2 => by
        first | exact hv_test θ ⟨h1, h2⟩ | exact hv_test θ ⟨h2, h1⟩
    | exact ae_eq_of_integral_contDiff_smul_eq (fun θ h1 h2 => by
        first | exact hv_test θ ⟨h1, h2⟩ | exact hv_test θ ⟨h2, h1⟩) hv_loc hpot_loc
  have hV_coord : ∀ u : E3, (fun x => ⟪V x, u⟫) =ᵐ[volume] (fun x => ⟪gravField 1 ρ x, u⟫) := by
    intro u
    have hVu_loc : LocallyIntegrable (fun x => ⟪V x, u⟫) volume :=
      locallyIntegrable_inner_const (hV2.locallyIntegrable (by norm_num)) u
    have hgu_loc : LocallyIntegrable (fun x => ⟪gravField 1 ρ x, u⟫) volume :=
      locallyIntegrable_inner_const (grav_integrable 1 hρ₁).2.2.2 u
    have htest_u : ∀ ψ : E3 → ℝ, IsTest ψ → ∫ x, ψ x • ⟪V x, u⟫ = ∫ x, ψ x • ⟪gravField 1 ρ x, u⟫ := by
      intro ψ hψ
      have hψ1 : ContDiff ℝ 1 ψ := contDiff_one_of_infty hψ.1
      have hF2 : MemLp (fun x => ψ x • u) 2 volume :=
        memLp_of_continuous_hasCompactSupport (hψ.1.continuous.smul continuous_const)
          (HasCompactSupport.of_support_subset_isCompact hψ.2 fun x hx =>
            subset_tsupport ψ fun h0 => hx (by simp [h0])) 2
      have hf65 : MemLp (fun x => fderiv ℝ ψ x u) (6 / 5) volume :=
        memLp_of_continuous_hasCompactSupport
          ((hψ1.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hasCompactSupport_fderiv_apply hψ u) (6 / 5)
      have hibp := (hvV.integral_eq hv6.aestronglyMeasurable hV2.aestronglyMeasurable
        hF2 hf65 (hasWeakDiv_smul_const hψ u)).2.2
      have hlhs : ∫ x, ⟪ψ x • u, V x⟫ = ∫ x, ψ x • ⟪V x, u⟫ := by
        congr 1; ext x
        rw [inner_smul_left, real_inner_comm]
        simp
      have hrhs : -∫ x, fderiv ℝ ψ x u * v x = ∫ x, gravPotential 1 ρ x * fderiv ℝ ψ x u := by
        have hcongr : ∫ x, fderiv ℝ ψ x u * v x = ∫ x, -(gravPotential 1 ρ x * fderiv ℝ ψ x u) := by
          refine integral_congr_ae (hv_eq.mono fun x hx => ?_)
          dsimp only
          rw [hx]; simp [gravPotential, newtonPot]; ring
        rw [hcongr, integral_neg, neg_neg]
      have hwg := gravPotential_weakGrad 1 hρ₁ hψ u
      calc ∫ x, ψ x • ⟪V x, u⟫
          = ∫ x, ⟪ψ x • u, V x⟫ := hlhs.symm
        _ = -∫ x, fderiv ℝ ψ x u * v x := hibp
        _ = ∫ x, gravPotential 1 ρ x * fderiv ℝ ψ x u := hrhs
        _ = ∫ x, ⟪gravField 1 ρ x, u⟫ * ψ x := hwg
        _ = ∫ x, ψ x • ⟪gravField 1 ρ x, u⟫ := by
            congr 1; ext x; rw [smul_eq_mul, mul_comm]
    first
    | exact ae_eq_of_integral_contDiff_smul_eq hVu_loc hgu_loc fun ψ h1 h2 => by
        first | exact htest_u ψ ⟨h1, h2⟩ | exact htest_u ψ ⟨h2, h1⟩
    | exact ae_eq_of_integral_contDiff_smul_eq (fun ψ h1 h2 => by
        first | exact htest_u ψ ⟨h1, h2⟩ | exact htest_u ψ ⟨h2, h1⟩) hVu_loc hgu_loc
  have hV_eq : V =ᵐ[volume] gravField 1 ρ := by
    let e0 : E3 := WithLp.toLp 2 (fun j : Fin 3 => if j.1 = 0 then (1 : ℝ) else 0)
    let e1 : E3 := WithLp.toLp 2 (fun j : Fin 3 => if j.1 = 1 then (1 : ℝ) else 0)
    let e2 : E3 := WithLp.toLp 2 (fun j : Fin 3 => if j.1 = 2 then (1 : ℝ) else 0)
    have he0 : ∀ k : Fin 3, e0 k = if k.1 = 0 then (1 : ℝ) else 0 := fun k => by simp [e0]
    have he1 : ∀ k : Fin 3, e1 k = if k.1 = 1 then (1 : ℝ) else 0 := fun k => by simp [e1]
    have he2 : ∀ k : Fin 3, e2 k = if k.1 = 2 then (1 : ℝ) else 0 := fun k => by simp [e2]
    have hspan : ∀ u : E3, u = u 0 • e0 + u 1 • e1 + u 2 • e2 := by
      intro u
      ext j
      rcases j with ⟨k, hk⟩
      match k, hk with
      | 0, hk =>
        have h : (⟨0, hk⟩ : Fin 3) = 0 := Fin.ext (show 0 = (0 : Fin 3).val by decide)
        rw [h]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, he1, he2]
        have hv : (0 : Fin 3).1 = 0 := by decide
        simp [hv] <;> ring
      | 1, hk =>
        have h : (⟨1, hk⟩ : Fin 3) = 1 := Fin.ext (show 1 = (1 : Fin 3).val by decide)
        rw [h]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, he1, he2]
        have hv : (1 : Fin 3).1 = 1 := by decide
        simp [hv] <;> ring
      | 2, hk =>
        have h : (⟨2, hk⟩ : Fin 3) = 2 := Fin.ext (show 2 = (2 : Fin 3).val by decide)
        rw [h]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0, he1, he2]
        have hv : (2 : Fin 3).1 = 2 := by decide
        simp [hv] <;> ring
      | k + 3, hk => omega
    filter_upwards [hV_coord e0, hV_coord e1, hV_coord e2] with x h0 h1 h2
    have hall : ∀ u : E3, ⟪V x, u⟫ = ⟪gravField 1 ρ x, u⟫ := by
      intro u
      rw [hspan u]
      simp only [inner_add_right, inner_smul_right, h0, h1, h2]
    have hsub : ⟪V x - gravField 1 ρ x, V x - gravField 1 ρ x⟫ = 0 := by
      rw [inner_sub_left, hall (V x - gravField 1 ρ x), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub)
  have hv_eq' : v =ᵐ[volume] fun x => -gravPotential 1 ρ x :=
    hv_eq.mono fun x hx => by rw [hx]; simp [gravPotential, newtonPot]
  exact hvV.congr hv_eq' hV_eq

/-- The potential of an integrable density in `L^(6/5)` is a limit of test functions in the Dirichlet norm, and the field is its gradient. -/
theorem grav_dirichlet (G : ℝ) {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) :
    HasDirichletGrad (fun x => -gravPotential G ρ x) (gravField G ρ) := by
  have h1 := (grav_dirichlet_one hρ₁ hρ).const_smul G
  have hv : (fun x => G * -gravPotential 1 ρ x) = fun x => -gravPotential G ρ x := by
    ext x; simp only [gravPotential]; ring
  have hV : (fun x => G • gravField 1 ρ x) = gravField G ρ := by
    funext x; simp only [gravField, neg_smul, one_smul, smul_neg]
  rwa [hv, hV] at h1

end MagneticThreshold

end
