/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Limits of bounded functions

Decreasing convex sets of bounded functions contain a sequence that converges almost everywhere, and a weak divergence passes to such a limit. -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem norm_toLp_sq {X F : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : X → F} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- Decreasing sets of functions with a common bound that contain with two functions also their mean: there is a sequence, the `n`-th member from the `n`-th set,
that converges almost everywhere. -/
theorem exists_ae_limit_of_midpoint {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : ℕ → Set (E3 → F)} (hne : ∀ n, (K n).Nonempty) (hanti : Antitone K)
    (hmid : ∀ n, ∀ f ∈ K n, ∀ g ∈ K n, (fun x => (1 / 2 : ℝ) • (f x + g x)) ∈ K n)
    {C : ℝ} (hK : ∀ n, ∀ f ∈ K n, AEStronglyMeasurable f volume ∧ ∀ᵐ x, ‖f x‖ ≤ C) :
    ∃ (f : ℕ → E3 → F) (g : E3 → F), (∀ n, f n ∈ K n) ∧ AEStronglyMeasurable g volume ∧ ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  let ν : Measure E3 := (volume : Measure E3).toFinite
  have hac : (volume : Measure E3) ≪ ν := absolutelyContinuous_toFinite volume
  have hac' : ν ≪ (volume : Measure E3) := toFinite_absolutelyContinuous volume
  have hmem : ∀ n, ∀ f ∈ K n, MemLp f 2 ν := fun n f hf =>
    MemLp.of_bound ((hK n f hf).1.mono_ac hac') C (hac'.ae_le (hK n f hf).2)
  let I : (E3 → F) → ℝ := fun f => ∫ x, ‖f x‖ ^ 2 ∂ν
  let d : ℕ → ℝ := fun n => sInf (I '' K n)
  have hI₀ : ∀ f, 0 ≤ I f := fun f => integral_nonneg fun x => by positivity
  have hbdd : ∀ n, BddBelow (I '' K n) := fun n => ⟨0, by rintro _ ⟨f, _, rfl⟩; exact hI₀ f⟩
  have hd_le : ∀ n, ∀ f ∈ K n, d n ≤ I f := fun n f hf => csInf_le (hbdd n) ⟨f, hf, rfl⟩
  have hex : ∀ n : ℕ, ∃ f ∈ K n, I f < d n + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ((hne n).image I) (lt_add_of_pos_right (d n) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨f, hf, hlt⟩
  choose f hf hfd using hex
  have hdmono : Monotone d := fun n m hnm => csInf_le_csInf (hbdd n) ((hne m).image I) (image_mono (hanti hnm))
  have hdb : BddAbove (range d) := by
    refine ⟨C ^ 2 * ν.real univ, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (hd_le n (f n) (hf n)).trans ?_
    calc I (f n) ≤ ∫ _x, C ^ 2 ∂ν := by
          refine integral_mono_ae ((hmem n _ (hf n)).integrable_norm_pow (by norm_num)) (integrable_const _) ?_
          filter_upwards [hac'.ae_le (hK n _ (hf n)).2] with x hx
          exact pow_le_pow_left₀ (norm_nonneg _) hx 2
      _ = C ^ 2 * ν.real univ := by simp [mul_comm]
  have hdlim : Tendsto d atTop (𝓝 (⨆ n, d n)) := tendsto_atTop_ciSup hdmono hdb
  have hdle : ∀ n, d n ≤ ⨆ n, d n := fun n => le_ciSup hdb n
  let u : ℕ → Lp F 2 ν := fun n => (hmem n _ (hf n)).toLp (f n)
  have hu : ∀ n, ‖u n‖ ^ 2 = I (f n) := fun n => norm_toLp_sq _
  let b : ℕ → ℝ := fun n => √(2 * ((⨆ n, d n) - d n) + 4 * (1 / ((n : ℝ) + 1)))
  have hdist : ∀ n m, n ≤ m → dist (u n) (u m) ≤ b n := by
    intro n m hnm
    have hfm : f m ∈ K n := hanti hnm (hf m)
    have h1 := hd_le n _ (hmid n _ (hf n) _ hfm)
    have h2 : I (fun x => (1 / 2 : ℝ) • (f n x + f m x)) = 1 / 4 * ‖u n + u m‖ ^ 2 := by
      have h3 : u n + u m = ((hmem n _ (hf n)).add (hmem m _ (hf m))).toLp (f n + f m) := (MemLp.toLp_add _ _).symm
      rw [h3, norm_toLp_sq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, norm_smul, mul_pow, Real.norm_eq_abs]
      norm_num
    rw [h2] at h1
    have h4 := parallelogram_law_with_norm ℝ (u n) (u m)
    have h5 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h6 := hu n
    have h7 := hu m
    have h8 := hfd n
    have h9 := hfd m
    have h10 := hdle m
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hb₀ : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((⨆ n, d n) - d n) + 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * ((⨆ n, d n) - ⨆ n, d n) + 4 * 0)) :=
      ((tendsto_const_nhds.sub hdlim).const_mul 2).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4)
    have h2 := h1.sqrt
    rw [sub_self, mul_zero, mul_zero, add_zero, Real.sqrt_zero] at h2
    exact h2
  have hcau : CauchySeq u := cauchySeq_of_le_tendsto_0' b hdist hb₀
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcau
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  refine ⟨fun k => f (ns k), v, fun k => hanti (hns.id_le k) (hf (ns k)), (Lp.aestronglyMeasurable v).mono_ac hac, hac.ae_le ?_⟩
  have hall : ∀ᵐ x ∂ν, ∀ n, u n x = f n x := ae_all_iff.2 fun n => (hmem n _ (hf n)).coeFn_toLp
  filter_upwards [hae, hall] with x hx hx'
  refine hx.congr fun k => hx' (ns k)

theorem weakDiv_integrable {F : E3 → E3} (hF : LocallyIntegrable F) {φ : E3 → ℝ} (hφ : IsTest φ) : Integrable fun x => fderiv ℝ φ x (F x) := by
  have hc : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have h1 : Integrable fun x => ‖fderiv ℝ φ x‖ • F x :=
    hF.integrable_smul_left_of_hasCompactSupport hc.norm (hφ.2.fderiv (𝕜 := ℝ)).norm
  refine h1.mono ?_ (ae_of_all _ fun x => ?_)
  · exact (ContinuousLinearMap.apply ℝ ℝ : E3 →L[ℝ] (E3 →L[ℝ] ℝ) →L[ℝ] ℝ).aestronglyMeasurable_comp₂ hF.aestronglyMeasurable hc.aestronglyMeasurable
  · rw [norm_smul, norm_norm]
    exact (fderiv ℝ φ x).le_opNorm _

/-- The weak divergence of the mean of two fields. -/
theorem HasWeakDiv.mid {F F' : E3 → E3} {f f' : E3 → ℝ} (h : HasWeakDiv F f) (h' : HasWeakDiv F' f') :
    HasWeakDiv (fun x => (1 / 2 : ℝ) • (F x + F' x)) fun x => (1 / 2 : ℝ) * (f x + f' x) := by
  refine ⟨(h.1.add h'.1).smul (1 / 2 : ℝ), (h.2.1.add h'.2.1).smul (1 / 2 : ℝ), fun φ hφ => ?_⟩
  have hi : ∀ {f : E3 → ℝ}, LocallyIntegrable f → Integrable fun x => f x * φ x := fun hf =>
    hf.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2
  have h1 : ∀ x, fderiv ℝ φ x ((1 / 2 : ℝ) • (F x + F' x)) = (1 / 2 : ℝ) * (fderiv ℝ φ x (F x) + fderiv ℝ φ x (F' x)) := fun x => by
    rw [map_smul, map_add, smul_eq_mul]
  have h2 : ∀ x, 1 / 2 * (f x + f' x) * φ x = (1 / 2 : ℝ) * (f x * φ x + f' x * φ x) := fun x => by ring
  simp_rw [h1, h2]
  rw [integral_const_mul, integral_const_mul, integral_add (weakDiv_integrable h.1 hφ) (weakDiv_integrable h'.1 hφ), integral_add (hi h.2.1) (hi h'.2.1),
    h.2.2 φ hφ, h'.2.2 φ hφ]
  ring

/-- The weak divergence passes to limits almost everywhere with a locally integrable bound. -/
theorem HasWeakDiv.of_ae_tendsto {F : ℕ → E3 → E3} {F' : E3 → E3} {f : ℕ → E3 → ℝ} {f' b c : E3 → ℝ} (h : ∀ n, HasWeakDiv (F n) (f n))
    (hb : LocallyIntegrable b) (hc : LocallyIntegrable c) (hFb : ∀ n, ∀ᵐ x, ‖F n x‖ ≤ b x) (hfc : ∀ n, ∀ᵐ x, ‖f n x‖ ≤ c x)
    (hF : ∀ᵐ x, Tendsto (fun n => F n x) atTop (𝓝 (F' x))) (hf : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (f' x))) : HasWeakDiv F' f' := by
  have hF'm : AEStronglyMeasurable F' volume := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h n).1.aestronglyMeasurable) hF
  have hf'm : AEStronglyMeasurable f' volume := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h n).2.1.aestronglyMeasurable) hf
  have hF'b : ∀ᵐ x, ‖F' x‖ ≤ b x := by
    filter_upwards [hF, ae_all_iff.2 hFb] with x hx hx'
    exact le_of_tendsto hx.norm (Eventually.of_forall hx')
  have hf'c : ∀ᵐ x, ‖f' x‖ ≤ c x := by
    filter_upwards [hf, ae_all_iff.2 hfc] with x hx hx'
    exact le_of_tendsto hx.norm (Eventually.of_forall hx')
  refine ⟨hb.mono hF'm (hF'b.mono fun x hx => hx.trans (le_abs_self _)), hc.mono hf'm (hf'c.mono fun x hx => hx.trans (le_abs_self _)), fun φ hφ => ?_⟩
  have hcont : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  have h1 : Tendsto (fun n => ∫ x, fderiv ℝ φ x (F n x)) atTop (𝓝 (∫ x, fderiv ℝ φ x (F' x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖fderiv ℝ φ x‖ * b x) (fun n => (weakDiv_integrable (h n).1 hφ).aestronglyMeasurable)
      (hb.integrable_smul_left_of_hasCompactSupport hcont.norm (hφ.2.fderiv (𝕜 := ℝ)).norm) (fun n => ?_) ?_
    · filter_upwards [hFb n] with x hx
      exact ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    · filter_upwards [hF] with x hx
      exact ((fderiv ℝ φ x).continuous.tendsto _).comp hx
  have h2 : Tendsto (fun n => ∫ x, f n x * φ x) atTop (𝓝 (∫ x, f' x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * c x)
      (fun n => ((h n).2.1.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2).aestronglyMeasurable)
      (hc.integrable_smul_left_of_hasCompactSupport hφ.1.continuous.norm hφ.2.norm) (fun n => ?_) ?_
    · filter_upwards [hfc n] with x hx
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    · filter_upwards [hf] with x hx
      exact hx.mul_const _
  refine tendsto_nhds_unique (h1.congr fun n => (h n).2.2 φ hφ) h2.neg

end MagneticThreshold

end
