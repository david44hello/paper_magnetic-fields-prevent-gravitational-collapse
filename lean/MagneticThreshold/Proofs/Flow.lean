/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.LipTest

/-! # The flow of a bounded Lipschitz field without divergence

Volume is preserved because `∫ φ (Ψ s x) dx` has the derivative `∫ ∇(φ ∘ Ψ s) · B = 0`: the weak divergence may be tested with Lipschitz functions. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- Two solutions for all times that agree at the time 0 are equal. -/
theorem trajectory_unique {B : E3 → E3} {K : ℝ≥0} (hK : LipschitzWith K B) {f g : ℝ → E3} (hf : ∀ t, HasDerivAt f (B (f t)) t)
    (hg : ∀ t, HasDerivAt g (B (g t)) t) (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  have hp : 0 < |t| + 1 := by positivity
  have h := ODE_solution_unique_of_mem_Ioo (v := fun _ => B) (s := fun _ => univ) (K := K) (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0)
    (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, hp⟩ (fun s _ => ⟨hf s, mem_univ _⟩) (fun s _ => ⟨hg s, mem_univ _⟩) h0
  exact h ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

theorem trajectory_dist_le {B : E3 → E3} {K : ℝ≥0} (hK : LipschitzWith K B) {f g : ℝ → E3} (hf : ∀ t, HasDerivAt f (B (f t)) t)
    (hg : ∀ t, HasDerivAt g (B (g t)) t) {t : ℝ} (ht : 0 ≤ t) : dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp (K * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => B) (K := K) (a := 0) (b := t) (fun _ => hK)
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => (hf s).hasDerivWithinAt)
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => (hg s).hasDerivWithinAt) le_rfl t ⟨ht, le_rfl⟩
  simpa using h

/-- A bounded Lipschitz field has a solution for all times through every point. -/
theorem exists_trajectory {B : E3 → E3} {K : ℝ≥0} (hK : LipschitzWith K B) {C : ℝ} (hC : ∀ x, ‖B x‖ ≤ C) (x : E3) :
    ∃ f : ℝ → E3, f 0 = x ∧ ∀ t, HasDerivAt f (B (f t)) t := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hloc : ∀ n : ℕ, ∃ α : ℝ → E3, α 0 = x ∧ ∀ t ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), HasDerivAt α (B (α t)) t := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hPL : IsPicardLindelof (fun _ : ℝ => B) (tmin := -((n : ℝ) + 1)) (tmax := (n : ℝ) + 1) ⟨0, by constructor <;> linarith⟩ x
        (C.toNNReal * ((n : ℝ≥0) + 1)) 0 C.toNNReal K := by
      refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ y _ => ?_, ?_⟩
      · rw [Real.coe_toNNReal C hC₀]
        exact hC y
      · simp
    obtain ⟨α, h0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hα using hloc
  have hagree : ∀ n m : ℕ, ∀ t : ℝ, |t| < (n : ℝ) + 1 → |t| < (m : ℝ) + 1 → α n t = α m t := by
    intro n m t hn hm
    let b : ℝ := min ((n : ℝ) + 1) ((m : ℝ) + 1)
    have hb : 0 < b := lt_min (by positivity) (by positivity)
    have h := ODE_solution_unique_of_mem_Ioo (v := fun _ => B) (s := fun _ => univ) (K := K) (a := -b) (b := b) (t₀ := 0) (f := α n) (g := α m)
      (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, hb⟩
      (fun s hs => ⟨hα n s ⟨by linarith [hs.1, min_le_left ((n : ℝ) + 1) ((m : ℝ) + 1)], hs.2.trans_le (min_le_left _ _)⟩, mem_univ _⟩)
      (fun s hs => ⟨hα m s ⟨by linarith [hs.1, min_le_right ((n : ℝ) + 1) ((m : ℝ) + 1)], hs.2.trans_le (min_le_right _ _)⟩, mem_univ _⟩)
      ((h0 n).trans (h0 m).symm)
    have ht : |t| < b := lt_min hn hm
    exact h (abs_lt.1 ht)
  let f : ℝ → E3 := fun t => α ⌈|t|⌉₊ t
  have hfα : ∀ n : ℕ, ∀ t : ℝ, |t| < (n : ℝ) + 1 → f t = α n t := fun n t ht =>
    hagree _ n t (lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)) ht
  refine ⟨f, by rw [hfα 0 0 (by simp), h0], fun t => ?_⟩
  let n : ℕ := ⌈|t|⌉₊
  have hn : |t| < (n : ℝ) + 1 := lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hev : f =ᶠ[𝓝 t] α n := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hn] with s hs
    exact hfα n s hs
  rw [hfα n t hn]
  exact (hα n t (abs_lt.1 hn)).congr_of_eventuallyEq hev

/-- Two measures that are finite on compact sets are equal if they give the same integral to every Lipschitz function with compact support. -/
theorem measure_ext_lipschitz {μ ν : Measure E3} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ φ : E3 → ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) → HasCompactSupport φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) : μ = ν := by
  have hcomp : ∀ A : Set E3, IsCompact A → μ A = ν A := by
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    let φ : ℕ → E3 → ℝ := fun n x => max 0 (1 - (n + 1 : ℝ) * Metric.infDist x A)
    have hφc : ∀ n, Continuous (φ n) := fun n => continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt A)))
    have hφ₀ : ∀ n x, 0 ≤ φ n x := fun n x => le_max_left _ _
    have hφ₁ : ∀ n x, φ n x ≤ 1 := fun n x => max_le zero_le_one (by nlinarith [Metric.infDist_nonneg (x := x) (s := A), n.cast_nonneg (α := ℝ)])
    have hφout : ∀ n x, x ∉ Metric.cthickening 1 A → φ n x = 0 := by
      intro n x hx
      have hx : 1 < Metric.infDist x A := by
        obtain ⟨y, hy, hxy⟩ := hA.exists_infDist_eq_dist hne x
        by_contra hcon
        exact hx (Metric.mem_cthickening_of_dist_le x y 1 A hy (hxy ▸ not_lt.1 hcon))
      refine max_eq_left ?_
      nlinarith [n.cast_nonneg (α := ℝ)]
    have hφs : ∀ n, HasCompactSupport (φ n) := fun n => HasCompactSupport.intro hA.cthickening (hφout n)
    have hφL : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (φ n) := by
      intro n
      have h1 : LipschitzWith (n + 1) fun x => (n + 1 : ℝ) * Metric.infDist x A := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        have h2 := (Metric.lipschitz_infDist_pt A).dist_le_mul x y
        rw [Real.dist_eq] at h2 ⊢
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        push_cast
        refine mul_le_mul_of_nonneg_left (by simpa using h2) (by positivity)
      have h3 := (LipschitzWith.const (α := E3) (1 : ℝ)).sub h1
      exact ⟨_, h3.const_max 0⟩
    have hlim : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) x)) := by
      intro x
      by_cases hx : x ∈ A
      · have h1 : ∀ n, φ n x = 1 := fun n => by simp [φ, Metric.infDist_zero_of_mem hx]
        simp [hx, h1]
      · have hd : 0 < Metric.infDist x A := (hA.isClosed.notMem_iff_infDist_pos hne).1 hx
        rw [indicator_of_notMem hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈1 / Metric.infDist x A⌉₊] with n hn
        have h1 : 1 / Metric.infDist x A ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        rw [div_le_iff₀ hd] at h1
        refine (max_eq_left ?_).symm
        nlinarith
    have hint : ∀ (m : Measure E3) [IsFiniteMeasureOnCompacts m], Tendsto (fun n => ∫ x, φ n x ∂m) atTop (𝓝 (m.real A)) := by
      intro m _
      have h1 : m.real A = ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂m := by
        rw [integral_indicator hA.measurableSet]
        simp
      rw [h1]
      refine tendsto_integral_of_dominated_convergence ((Metric.cthickening 1 A).indicator fun _ => (1 : ℝ)) (fun n => (hφc n).aestronglyMeasurable) ?_ (fun n => ae_of_all _ fun x => ?_)
        (ae_of_all _ hlim)
      · rw [integrable_indicator_iff Metric.isClosed_cthickening.measurableSet]
        exact integrableOn_const hA.cthickening.measure_lt_top.ne
      · by_cases hx : x ∈ Metric.cthickening 1 A
        · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hφ₀ n x)]
          exact hφ₁ n x
        · rw [indicator_of_notMem hx, hφout n x hx, norm_zero]
    have heq : μ.real A = ν.real A := by
      refine tendsto_nhds_unique (hint μ) ((hint ν).congr fun n => (h (φ n) (hφL n) (hφs n)).symm)
    exact (measureReal_eq_measureReal_iff hA.measure_lt_top.ne hA.measure_lt_top.ne).1 heq
  refine Measure.ext_of_generateFrom_of_iUnion {A : Set E3 | IsCompact A} (fun n : ℕ => Metric.closedBall 0 n) ?_ ?_ ?_ (fun n => isCompact_closedBall 0 _)
    (fun n => measure_closedBall_lt_top.ne) hcomp
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA => IsCompact.measurableSet hA)
    rw [BorelSpace.measurable_eq (α := E3), borel_eq_generateFrom_isClosed]
    refine MeasurableSpace.generateFrom_le fun F hF => ?_
    have h1 : F = ⋃ n : ℕ, F ∩ Metric.closedBall 0 n := by
      rw [← inter_iUnion, Metric.iUnion_closedBall_nat, inter_univ]
    rw [h1]
    exact MeasurableSet.iUnion fun n => MeasurableSpace.measurableSet_generateFrom ((isCompact_closedBall 0 _).inter_left hF)
  · exact fun A hA A' hA' _ => IsCompact.inter hA hA'
  · exact Metric.iUnion_closedBall_nat 0

/-- The flow exists for all times, is unique, preserves volume, is a group and is Lipschitz at each time. -/
theorem flow_facts {B : E3 → E3} (hB : IsRegularField B) :
    ∃ Ψ : ℝ → E3 → E3, IsFlow B Ψ ∧ (∀ Ψ' : ℝ → E3 → E3, IsFlow B Ψ' → Ψ' = Ψ) ∧ (∀ s, MeasurePreserving (Ψ s) volume volume) ∧
      (∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x)) ∧ (∀ s, ∃ K : ℝ≥0, LipschitzWith K (Ψ s)) ∧ Continuous fun p : ℝ × E3 => Ψ p.1 p.2 := by
  obtain ⟨C, hC⟩ := hB.bounded
  obtain ⟨K, hK⟩ := hB.lipschitz
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  choose f hf0 hf using exists_trajectory hK hC
  let Ψ : ℝ → E3 → E3 := fun s x => f x s
  have hΨ : IsFlow B Ψ := ⟨hf0, fun s x => hf x s⟩
  have hgrp : ∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x) := by
    intro s t x
    refine trajectory_unique hK (f := fun s => Ψ (s + t) x) (g := fun s => Ψ s (Ψ t x)) (fun r => ?_) (fun r => hf _ r) ?_ s
    · exact (hf x (r + t)).comp_add_const r t
    · simp only [zero_add]
      exact (hf0 _).symm
  have hlip : ∀ s, ∃ K' : ℝ≥0, LipschitzWith K' (Ψ s) := by
    intro s
    refine ⟨(Real.exp (K * |s|)).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
    rcases le_total 0 s with hs | hs
    · have h := trajectory_dist_le hK (hf x) (hf y) hs
      rw [hf0, hf0] at h
      rwa [abs_of_nonneg hs]
    · have hneg : ∀ z t, HasDerivAt (fun t => f z (-t)) ((-B) (f z (-t))) t := by
        intro z t
        have h1 : HasDerivAt (fun t => f z (-t)) ((-1 : ℝ) • B (f z (-t))) t := (hf z (-t)).scomp t (hasDerivAt_neg t)
        rw [neg_one_smul] at h1
        exact h1
      have hK' : LipschitzWith K (-B) := hK.neg
      have h := trajectory_dist_le hK' (hneg x) (hneg y) (neg_nonneg.2 hs)
      simp only [neg_neg, neg_zero, hf0] at h
      rwa [abs_of_nonpos hs]
  have htime : ∀ x, LipschitzWith C.toNNReal fun s => Ψ s x := by
    intro x
    refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hf x t).differentiableAt) fun t => ?_
    rw [(hf x t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal C hC₀]
    exact hC _
  have hdisp : ∀ s x, ‖Ψ s x - x‖ ≤ C * |s| := by
    intro s x
    have h := (htime x).dist_le_mul s 0
    rwa [Real.coe_toNNReal C hC₀, dist_eq_norm, show Ψ 0 x = x from hf0 x, Real.dist_eq, sub_zero] at h
  have hcont : Continuous fun p : ℝ × E3 => Ψ p.1 p.2 :=
    continuous_prod_of_continuous_lipschitzWith _ C.toNNReal (fun s => (hlip s).choose_spec.continuous) htime
  have hsc : ∀ s, Continuous (Ψ s) := fun s => (hlip s).choose_spec.continuous
  have hinv : ∀ s x, Ψ s (Ψ (-s) x) = x := fun s x => by
    rw [← hgrp, add_neg_cancel]
    exact hf0 x
  refine ⟨Ψ, hΨ, ?_, ?_, hgrp, hlip, hcont⟩
  · intro Ψ' hΨ'
    funext s x
    exact trajectory_unique hK (fun t => hΨ'.deriv t x) (hf x) ((hΨ'.zero x).trans (hf0 x).symm) s
  -- the integral of a Lipschitz function does not change
  have hconst : ∀ φ : E3 → ℝ, (∃ K : ℝ≥0, LipschitzWith K φ) → HasCompactSupport φ → ∀ s, ∫ x, φ (Ψ s x) = ∫ x, φ x := by
    rintro φ ⟨L, hL⟩ hφ s
    obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : E3)
    have hφR : ∀ x, R < ‖x‖ → φ x = 0 := by
      intro x hx
      by_contra hne
      have h1 := hR (subset_tsupport φ hne)
      rw [mem_closedBall_zero_iff] at h1
      linarith
    let I : ℝ → ℝ := fun s => ∫ x, φ (Ψ s x)
    have hder : ∀ s, HasDerivAt I 0 s := by
      intro s
      obtain ⟨Ks, hKs⟩ := hlip s
      let u : E3 → ℝ := fun x => φ (Ψ s x)
      have huL : LipschitzWith (L * Ks) u := hL.comp hKs
      have huR : ∀ x, R + C * |s| < ‖x‖ → u x = 0 := by
        intro x hx
        refine hφR _ ?_
        have h1 := hdisp s x
        have h2 := norm_sub_norm_le x (Ψ s x)
        rw [norm_sub_rev] at h2
        linarith
      have hus : HasCompactSupport u := by
        refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (R + C * |s|)) fun x hx => huR x ?_
        simpa using hx
      have hzero : ∫ x, fderiv ℝ u x (B x) = 0 := by
        rw [hB.div_eq.lipschitz_test ⟨_, huL⟩ hus]
        simp
      let R' : ℝ := R + C * |s| + C
      have hF : HasDerivAt (fun h => ∫ x, u (Ψ h x)) (∫ x, fderiv ℝ u x (B x)) 0 := by
        refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun h x => u (Ψ h x)) (F' := fun x => fderiv ℝ u x (B x)) (x₀ := 0)
          (s := Metric.ball 0 1) (bound := (Metric.closedBall (0 : E3) R').indicator fun _ => (L * Ks : ℝ) * C)
          (Metric.ball_mem_nhds _ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
        · exact Eventually.of_forall fun h => (huL.continuous.comp (hsc h)).aestronglyMeasurable
        · have h1 : (fun x => u (Ψ 0 x)) = u := by
            funext x
            rw [show Ψ 0 x = x from hf0 x]
          simp only [h1]
          exact huL.continuous.integrable_of_hasCompactSupport hus
        · exact (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).aestronglyMeasurable_comp₂ hK.continuous.aestronglyMeasurable
            (measurable_fderiv ℝ u).aestronglyMeasurable
        · refine ae_of_all _ fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : E3) R'
          · rw [indicator_of_mem hx]
            have h1 := (huL.comp (htime x)).lipschitzOnWith (s := Metric.ball (0 : ℝ) 1)
            have h2 : Real.nnabs ((L * Ks : ℝ) * C) = L * Ks * C.toNNReal := by
              apply NNReal.eq
              rw [Real.coe_nnabs, abs_of_nonneg (by positivity)]
              push_cast
              rw [Real.coe_toNNReal C hC₀]
            rw [h2]
            exact h1
          · rw [indicator_of_notMem hx]
            have h1 : ∀ h ∈ Metric.ball (0 : ℝ) 1, u (Ψ h x) = 0 := by
              intro h hh
              refine huR _ ?_
              have h2 := hdisp h x
              have h3 := norm_sub_norm_le x (Ψ h x)
              rw [norm_sub_rev] at h3
              have h4 : |h| < 1 := by simpa using hh
              have h5 : C * |h| ≤ C := mul_le_of_le_one_right hC₀ h4.le
              have h6 : R' < ‖x‖ := by simpa using hx
              simp only [R'] at h6
              linarith
            intro h hh h' hh'
            simp only [h1 h hh, h1 h' hh', edist_self]
            exact zero_le
        · rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
          exact integrableOn_const measure_closedBall_lt_top.ne
        · filter_upwards [huL.ae_differentiableAt] with x hx
          have h1 : HasFDerivAt u (fderiv ℝ u x) (Ψ 0 x) := by
            rw [show Ψ 0 x = x from hf0 x]
            exact hx.hasFDerivAt
          have h2 := h1.comp_hasDerivAt (0 : ℝ) (hf x 0)
          rw [hf0 x] at h2
          exact h2
      rw [hzero] at hF
      have h3 : I = fun t => (fun h => ∫ x, u (Ψ h x)) (t - s) := by
        funext t
        simp only [I, u]
        congr 1
        funext x
        rw [← hgrp, add_sub_cancel]
      rw [h3]
      have h4 : HasDerivAt (fun h => ∫ x, u (Ψ h x)) 0 (s - s) := by
        rw [sub_self]
        exact hF
      exact h4.comp_sub_const s s
    have h1 := is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) s 0
    simp only [I] at h1
    rw [h1]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [show Ψ 0 x = x from hf0 x])
  intro s
  refine ⟨(hsc s).measurable, ?_⟩
  let e : E3 ≃ₜ E3 := ⟨⟨Ψ s, Ψ (-s), fun x => by have := hinv (-s) x; rwa [neg_neg] at this, hinv s⟩, hsc s, hsc (-s)⟩
  have hfin : IsFiniteMeasureOnCompacts (Measure.map (Ψ s) (volume : Measure E3)) := by
    refine ⟨fun A hA => ?_⟩
    rw [Measure.map_apply (hsc s).measurable hA.measurableSet]
    exact (e.isCompact_preimage.2 hA).measure_lt_top
  refine measure_ext_lipschitz fun φ hφ hφs => ?_
  rw [integral_map (hsc s).measurable.aemeasurable hφ.choose_spec.continuous.aestronglyMeasurable]
  exact hconst φ hφ hφs s

end MagneticThreshold

end
