/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Outer
public import MagneticThreshold.Proofs.RearrangedEnergy
public import MagneticThreshold.Proofs.WeakLimit

/-! # Theorem 10 (b): what a star costs -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma density_of_domination {f g : E3 → ℝ} (hg : IsDensity g)
    (hf : AEStronglyMeasurable f volume) (hf₀ : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ g x) : IsDensity f := by
  have hnorm : ∀ᵐ x ∂volume, ‖f x‖ ≤ g x :=
    Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ x)] using hle x
  have hnorm' : ∀ᵐ x ∂volume, ‖f x‖ ≤ ‖g x‖ :=
    Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ x),
        abs_of_nonneg (hg.nonneg x)] using hle x
  refine ⟨hf₀, ?_, ?_⟩
  · first
    | exact hg.integrable.mono' hf hnorm
    | exact hg.integrable.mono' hf hnorm'
    | exact hg.integrable.mono hf hnorm'
  · first
    | exact hg.memLp.mono' hf hnorm
    | exact hg.memLp.mono' hf hnorm'
    | exact hg.memLp.mono hf hnorm'

private lemma outerField_locallyIntegrable {B₀ : ℝ} {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume)
    (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume) :
    LocallyIntegrable (fun x => Bext x + b x) := by
  have hBextTop : MemLp Bext ∞ volume :=
    memLp_top_of_bound hmeas B₀ hext
  have hBext : LocallyIntegrable Bext := by
    first
    | exact hBextTop.locallyIntegrable (by simp)
    | exact hBextTop.locallyIntegrable
  have hb' : LocallyIntegrable b := by
    first
    | exact hb.locallyIntegrable (by norm_num)
    | exact hb.locallyIntegrable
  exact hBext.add hb'

private lemma outerConst_mono_mass {G lam B₀ M₁ M₂ : ℝ}
    (hG : 0 ≤ G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀)
    (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) :
    outerConst G lam B₀ M₁ ≤ outerConst G lam B₀ M₂ := by
  unfold outerConst
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hM₁ hM (by norm_num))
    (by positivity)

private lemma gravEnergy_eq_neg_abs {G : ℝ} (hG : 0 < G) (ρ : E3 → ℝ) :
    gravEnergy G ρ = -|gravEnergy G ρ| := by
  rw [abs_gravEnergy hG]
  unfold gravEnergy
  ring

private lemma gravEnergy_congr_density_ae (G : ℝ) {f g : E3 → ℝ}
    (hfg : f =ᵐ[volume] g) :
    gravEnergy G f = gravEnergy G g := by
  have hfield : gravField G f = gravField G g := by
    funext x
    unfold gravField
    congr 1
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  simp only [gravEnergy, hfield]

private lemma gravEnergy_zero_of_mass_zero (G : ℝ) {ρ : E3 → ℝ}
    (hρ : IsDensity ρ) (hmass : (∫ x, ρ x) = 0) :
    gravEnergy G ρ = 0 := by
  have hae : ρ =ᵐ[volume] (fun _ => 0) := by
    first
    | exact (integral_eq_zero_iff_of_nonneg hρ.nonneg hρ.integrable).mp hmass
    | exact (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hρ.nonneg) hρ.integrable).mp hmass
    | exact (integral_eq_zero_iff_of_nonneg hρ.integrable hρ.nonneg).mp hmass
    | exact (integral_eq_zero_iff_of_nonneg_ae hρ.integrable
        (Filter.Eventually.of_forall hρ.nonneg)).mp hmass
  rw [gravEnergy_congr_density_ae G hae]
  simp [gravEnergy, gravField]

private lemma sqrt_le_add_sqrt_of_le {a c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (h : a ≤ t ^ 2 + c) :
    √a ≤ t + √c := by
  have hsq : a ≤ (t + √c) ^ 2 := by
    nlinarith only [h, Real.sq_sqrt hc,
      mul_nonneg ht (Real.sqrt_nonneg c)]
  calc
    √a ≤ √((t + √c) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = t + √c := by
      rw [Real.sqrt_sq_eq_abs,
        abs_of_nonneg (add_nonneg ht (Real.sqrt_nonneg c))]

private lemma slip_algebra {lam w A H Z E T C : ℝ}
    (hlam : 0 ≤ lam) (hw : w ≤ 1) (hA : 0 ≤ A)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hE : E ≤ T + (1 - w) * A)
    (hH : H ≤ lam ^ 2 * E + C)
    (htri : √A ≤ √H + √Z) :
    (1 - lam * √(1 - w)) * √A ≤ √Z + √(lam ^ 2 * T + C) := by
  have ht : 0 ≤ lam * √(1 - w) * √A :=
    mul_nonneg (mul_nonneg hlam (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have ht_sq :
      (lam * √(1 - w) * √A) ^ 2 = lam ^ 2 * ((1 - w) * A) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hw), Real.sq_sqrt hA]
    ring
  have hmul :
      lam ^ 2 * E ≤ lam ^ 2 * (T + (1 - w) * A) :=
    mul_le_mul_of_nonneg_left hE (sq_nonneg lam)
  have hbound :
      H ≤ (lam * √(1 - w) * √A) ^ 2 + (lam ^ 2 * T + C) := by
    rw [ht_sq]
    nlinarith only [hH, hmul]
  have hc : 0 ≤ lam ^ 2 * T + C :=
    add_nonneg (mul_nonneg (sq_nonneg lam) hT) hC
  have hroot :
      √H ≤ lam * √(1 - w) * √A + √(lam ^ 2 * T + C) :=
    sqrt_le_add_sqrt_of_le hc ht hbound
  nlinarith only [htri, hroot]

private lemma lightPart_zero {G lam₁ : ℝ} (hlam : 0 ≤ lam₁)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) (B : E3 → E3) :
    IsLightPart G lam₁ ρ B (fun _ => 0) := by
  refine ⟨aestronglyMeasurable_const, ?_, ?_⟩
  · intro x
    exact ⟨le_rfl, hρ.nonneg x⟩
  · refine ⟨(fun _ => 0), ?_, ?_⟩
    · refine ⟨memLp_top_of_bound aestronglyMeasurable_const 0 (by simp), ?_⟩
      have hzF : LocallyIntegrable (fun _ : E3 => (0 : E3)) := by
        first
        | exact (continuous_const : Continuous (fun _ : E3 => (0 : E3))).locallyIntegrable
        | exact (continuous_const : Continuous (fun _ : E3 => (0 : E3))).locallyIntegrable volume
      have hzf : LocallyIntegrable (fun _ : E3 => (0 : ℝ)) := by
        first
        | exact (continuous_const : Continuous (fun _ : E3 => (0 : ℝ))).locallyIntegrable
        | exact (continuous_const : Continuous (fun _ : E3 => (0 : ℝ))).locallyIntegrable volume
      refine ⟨?_, ?_, ?_⟩
      · simpa only [zero_smul] using hzF
      · simpa only [mul_zero] using hzf
      · intro φ hφ
        simp
    · filter_upwards [] with x
      simpa only [abs_zero] using mul_nonneg (Real.sqrt_nonneg G) hlam

/-- The least mass that has to be taken away is attained. -/
theorem prove_excessMass_attained {G lam₁ : ℝ} (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3} (hB : LocallyIntegrable B) {ρ : E3 → ℝ}
    (hρ : IsDensity ρ) : ∃ ρ₁, IsLightPart G lam₁ ρ B ρ₁ ∧ excessMass G lam₁ ρ B = ∫ x, (ρ x - ρ₁ x) := by
  let A : Set ℝ := {m : ℝ | ∃ ρ₁ : E3 → ℝ, IsLightPart G lam₁ ρ B ρ₁ ∧ m = ∫ x, (ρ x - ρ₁ x)}
  have hAbdd : BddBelow A := by
    refine ⟨0, ?_⟩
    rintro m ⟨ρ₁, hl, rfl⟩
    exact integral_nonneg fun x => sub_nonneg.2 (hl.2.1 x).2
  have hAne : A.Nonempty := ⟨_, fun _ => 0, lightPart_zero hlam.le hρ B, rfl⟩
  have he : excessMass G lam₁ ρ B = sInf A := rfl
  let c : ℝ := √G * lam₁
  have hc : 0 ≤ c := by positivity
  have hρm : AEStronglyMeasurable ρ volume := hρ.integrable.aestronglyMeasurable
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  -- the share that stays, and the loading function, as one map into the plane
  let K : ℕ → Set (E3 → E2) := fun n => {p | AEStronglyMeasurable p volume ∧ (∀ᵐ x, 0 ≤ p x 0 ∧ p x 0 ≤ 1 ∧ |p x 1| ≤ c) ∧
    HasWeakDiv (fun x => p x 1 • B x) (fun x => 4 * Real.pi * G * (p x 0 * ρ x)) ∧ ∫ x, (ρ x - p x 0 * ρ x) ≤ sInf A + 1 / ((n : ℝ) + 1)}
  have hcoord : ∀ {p : E3 → E2}, AEStronglyMeasurable p volume → ∀ i, AEStronglyMeasurable (fun x => p x i) volume := fun hp i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hp
  have hint : ∀ {p : E3 → E2}, AEStronglyMeasurable p volume → (∀ᵐ x, 0 ≤ p x 0 ∧ p x 0 ≤ 1 ∧ |p x 1| ≤ c) → Integrable fun x => p x 0 * ρ x := by
    intro p hp hb
    refine hρ.integrable.mono ((hcoord hp 0).mul hρm) ?_
    filter_upwards [hb] with x hx
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2.1
  have hne : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨m, ⟨ρ₁, ⟨hρ₁m, hρ₁, h, hh, hhb⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hAne (lt_add_of_pos_right (sInf A) (hpos n))
    let p : E3 → E2 := fun x => !₂[ρ₁ x / ρ x, h x]
    have hp0 : ∀ x, p x 0 = ρ₁ x / ρ x := fun x => rfl
    have hp1 : ∀ x, p x 1 = h x := fun x => rfl
    have hpρ : ∀ x, p x 0 * ρ x = ρ₁ x := by
      intro x
      rw [hp0]
      rcases (hρ.nonneg x).eq_or_lt with h0 | h0
      · have h1 : ρ₁ x = 0 := le_antisymm ((hρ₁ x).2.trans h0.symm.le) (hρ₁ x).1
        rw [← h0, h1, mul_zero]
      · exact div_mul_cancel₀ _ h0.ne'
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · have h1 : AEMeasurable (fun x => ![ρ₁ x / ρ x, h x]) volume := by
        refine aemeasurable_pi_iff.2 fun i => ?_
        fin_cases i
        · exact hρ₁m.aemeasurable.div hρm.aemeasurable
        · exact hh.bounded.aestronglyMeasurable.aemeasurable
      exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp_aemeasurable h1).aestronglyMeasurable
    · filter_upwards [hhb] with x hx
      rw [hp0, hp1]
      exact ⟨div_nonneg (hρ₁ x).1 (hρ.nonneg x), div_le_one_of_le₀ (hρ₁ x).2 (hρ.nonneg x), hx⟩
    · simp_rw [hpρ, hp1]
      exact hh.div_eq
    · simp_rw [hpρ]
      exact hlt.le
  have hanti : Antitone K := by
    intro n m hnm p hp
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans ?_⟩
    have h1 : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hmid : ∀ n, ∀ f ∈ K n, ∀ g ∈ K n, (fun x => (1 / 2 : ℝ) • (f x + g x)) ∈ K n := by
    intro n f hf g hg
    have e : ∀ x i, ((1 / 2 : ℝ) • (f x + g x)) i = 1 / 2 * (f x i + g x i) := fun x i => by
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    refine ⟨(hf.1.add hg.1).const_smul (1 / 2 : ℝ), ?_, ?_, ?_⟩
    · filter_upwards [hf.2.1, hg.2.1] with x h1 h2
      rw [e, e]
      refine ⟨by linarith [h1.1, h2.1], by linarith [h1.2.1, h2.2.1], ?_⟩
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := abs_add_le (f x 1) (g x 1)
      linarith [h1.2.2, h2.2.2]
    · have h1 := hf.2.2.1.mid hg.2.2.1
      convert h1 using 2 with x x
      · rw [e]
        module
      · rw [e]
        ring
    · have hif : Integrable fun x => ρ x - f x 0 * ρ x := hρ.integrable.sub (hint hf.1 hf.2.1)
      have hig : Integrable fun x => ρ x - g x 0 * ρ x := hρ.integrable.sub (hint hg.1 hg.2.1)
      have h1 : ∀ x, ρ x - ((1 / 2 : ℝ) • (f x + g x)) 0 * ρ x = 1 / 2 * ((ρ x - f x 0 * ρ x) + (ρ x - g x 0 * ρ x)) := fun x => by
        rw [e]
        ring
      simp_rw [h1]
      rw [integral_const_mul, integral_add hif hig]
      linarith [hf.2.2.2, hg.2.2.2]
  have hK : ∀ n, ∀ f ∈ K n, AEStronglyMeasurable f volume ∧ ∀ᵐ x, ‖f x‖ ≤ 1 + c := by
    intro n f hf
    refine ⟨hf.1, ?_⟩
    filter_upwards [hf.2.1] with x hx
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have h1 : f x 0 ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1]
    have h2 : f x 1 ^ 2 ≤ c ^ 2 := sq_le_sq' (abs_le.1 hx.2.2).1 (abs_le.1 hx.2.2).2
    nlinarith
  obtain ⟨f, g, hfK, hgm, hlim⟩ := exists_ae_limit_of_midpoint hne hanti hmid hK
  have hlimi : ∀ᵐ x, ∀ i, Tendsto (fun n => f n x i) atTop (𝓝 (g x i)) := by
    filter_upwards [hlim] with x hx i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).continuous.tendsto _).comp hx
  have hfb : ∀ᵐ x, ∀ n, 0 ≤ f n x 0 ∧ f n x 0 ≤ 1 ∧ |f n x 1| ≤ c := ae_all_iff.2 fun n => (hfK n).2.1
  have hgb : ∀ᵐ x, 0 ≤ g x 0 ∧ g x 0 ≤ 1 ∧ |g x 1| ≤ c := by
    filter_upwards [hlimi, hfb] with x hx hb
    exact ⟨ge_of_tendsto' (hx 0) fun n => (hb n).1, le_of_tendsto' (hx 0) fun n => (hb n).2.1, le_of_tendsto' (hx 1).abs fun n => (hb n).2.2⟩
  -- the share, corrected on a null set
  let a : E3 → ℝ := fun x => max 0 (min 1 (g x 0))
  have ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1 := fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hag : ∀ᵐ x, a x = g x 0 := by
    filter_upwards [hgb] with x hx
    simp only [a]
    rw [min_eq_right hx.2.1, max_eq_right hx.1]
  have ham : AEStronglyMeasurable a volume := (hcoord hgm 0).congr (hag.mono fun x hx => hx.symm)
  have hlight : IsLightPart G lam₁ ρ B fun x => a x * ρ x := by
    refine ⟨ham.mul hρm, fun x => ⟨mul_nonneg (ha x).1 (hρ.nonneg x), mul_le_of_le_one_left (hρ.nonneg x) (ha x).2⟩, fun x => g x 1, ⟨?_, ?_⟩, ?_⟩
    · exact memLp_top_of_bound (hcoord hgm 1) c (hgb.mono fun x hx => hx.2.2)
    · have hBn : LocallyIntegrable fun x => ‖B x‖ := hB.mono hB.aestronglyMeasurable.norm (ae_of_all _ fun x => by simp)
      have hC : 0 ≤ 4 * Real.pi * G := by positivity
      refine HasWeakDiv.of_ae_tendsto (F := fun n x => f n x 1 • B x) (f := fun n x => 4 * Real.pi * G * (f n x 0 * ρ x)) (b := fun x => c * ‖B x‖)
        (c := fun x => 4 * Real.pi * G * ρ x) (fun n => (hfK n).2.2.1) (hBn.smul c) (hρ.integrable.locallyIntegrable.smul (4 * Real.pi * G))
        (fun n => ?_) (fun n => ?_) ?_ ?_
      · filter_upwards [hfb] with x hx
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hx n).2.2 (norm_nonneg _)
      · filter_upwards [hfb] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (mul_nonneg (hx n).1 (hρ.nonneg x)))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hρ.nonneg x) (hx n).2.1) hC
      · filter_upwards [hlimi] with x hx
        exact (hx 1).smul_const _
      · filter_upwards [hlimi, hag] with x hx hx'
        simp only [hx']
        exact ((hx 0).mul_const _).const_mul _
    · exact hgb.mono fun x hx => hx.2.2
  refine ⟨_, hlight, ?_⟩
  rw [he]
  refine le_antisymm (csInf_le hAbdd ⟨_, hlight, rfl⟩) ?_
  have hlimI : Tendsto (fun n => ∫ x, (ρ x - f n x 0 * ρ x)) atTop (𝓝 (∫ x, (ρ x - a x * ρ x))) := by
    refine tendsto_integral_of_dominated_convergence ρ (fun n => hρm.sub ((hcoord (hfK n).1 0).mul hρm)) hρ.integrable (fun n => ?_) ?_
    · filter_upwards [hfb] with x hx
      have h1 : 0 ≤ f n x 0 * ρ x := mul_nonneg (hx n).1 (hρ.nonneg x)
      have h2 : f n x 0 * ρ x ≤ ρ x := mul_le_of_le_one_left (hρ.nonneg x) (hx n).2.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    · filter_upwards [hlimi, hag] with x hx hx'
      simp only [hx']
      exact tendsto_const_nhds.sub ((hx 0).mul_const _)
  refine le_of_tendsto_of_tendsto hlimI ?_ (Eventually.of_forall fun n => (hfK n).2.2.2)
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem prove_slip_b {G E₀ B₀ lam₁ w K U Q R₂ : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀)
    (hlam₁ : 0 < lam₁) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    {ρ ρA σ : E3 → ℝ} {Bext b : E3 → E3} (hρA : IsDensity ρA)
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hE : K + U + magEnergy b + gravEnergy G ρ ≤ E₀ + Q) (hw : w * |gravEnergy G ρA| ≤ K + U - Q)
    (hσ : IsRearrangement ρA σ) (hR₂ : 0 ≤ R₂)
    (hM₂ : ∫ x in Metric.closedBall 0 R₂, σ x = excessMass G lam₁ ρA fun x => Bext x + b x) :
    (1 - lam₁ * √(1 - w)) * √|gravEnergy G ρA| ≤
      √|gravEnergy G ((Metric.closedBall 0 R₂).indicator σ)| +
        √(lam₁ ^ 2 * max (E₀ + (|gravEnergy G ρ| - |gravEnergy G ρA|)) 0 + outerConst G lam₁ B₀ (∫ x, ρA x)) := by
  have hB : LocallyIntegrable (fun x => Bext x + b x) :=
    outerField_locallyIntegrable hmeas hext hb
  obtain ⟨ρ₁, hlight, hatt⟩ :=
    prove_excessMass_attained hG hlam₁ hB hρA
  have hρ₁ : IsDensity ρ₁ :=
    density_of_domination hρA hlight.1
      (fun x => (hlight.2.1 x).1)
      (fun x => (hlight.2.1 x).2)
  have hρ₂ : IsDensity (fun x => ρA x - ρ₁ x) :=
    density_of_domination hρA
      (hρA.integrable.aestronglyMeasurable.sub hlight.1)
      (fun x => sub_nonneg.mpr (hlight.2.1 x).2)
      (fun x => sub_le_self _ (hlight.2.1 x).1)
  have hmass₁ : 0 ≤ ∫ x, ρ₁ x :=
    integral_nonneg hρ₁.nonneg
  have hmassA : 0 ≤ ∫ x, ρA x :=
    integral_nonneg hρA.nonneg
  have hmass_le : (∫ x, ρ₁ x) ≤ ∫ x, ρA x :=
    integral_mono hρ₁.integrable hρA.integrable
      (fun x => (hlight.2.1 x).2)
  have hconst :
      outerConst G lam₁ B₀ (∫ x, ρ₁ x) ≤
        outerConst G lam₁ B₀ (∫ x, ρA x) :=
    outerConst_mono_mass (le_of_lt hG) (le_of_lt hlam₁) hB₀
      hmass₁ hmass_le
  rcases hlight.2.2 with ⟨h, hh, hsup⟩
  have houter :
      |gravEnergy G ρ₁| ≤
        lam₁ ^ 2 * magEnergy b + outerConst G lam₁ B₀ (∫ x, ρA x) :=
    (prove_theorem_outer hG (le_of_lt hlam₁) hB₀
      hmeas hext hb hρ₁ hh hsup).trans (by linarith only [hconst])
  have hinner :
      |gravEnergy G (fun x => ρA x - ρ₁ x)| ≤
        |gravEnergy G ((Metric.closedBall 0 R₂).indicator σ)| :=
    gravEnergy_le_innermost hG hρA hρ₂
      (fun x => sub_le_self _ (hlight.2.1 x).1)
      hσ hR₂ (hM₂.trans hatt)
  have hsum : (fun x => ρ₁ x + (ρA x - ρ₁ x)) = ρA := by
    funext x
    ring
  have htri :=
    sqrt_gravEnergy_add hG hρ₁.integrable hρ₁.memLp hρ₂.integrable hρ₂.memLp
  rw [hsum] at htri
  have htri' :
      √|gravEnergy G ρA| ≤
        √|gravEnergy G ρ₁| +
          √|gravEnergy G ((Metric.closedBall 0 R₂).indicator σ)| := by
    have hroot := Real.sqrt_le_sqrt hinner
    linarith only [htri, hroot]
  have hE' := hE
  rw [gravEnergy_eq_neg_abs hG ρ] at hE'
  have hEb :
      magEnergy b ≤
        max (E₀ + (|gravEnergy G ρ| - |gravEnergy G ρA|)) 0 +
          (1 - w) * |gravEnergy G ρA| := by
    have hmax :=
      le_max_left (E₀ + (|gravEnergy G ρ| - |gravEnergy G ρA|)) (0 : ℝ)
    nlinarith only [hE', hw, hmax]
  have hC : 0 ≤ outerConst G lam₁ B₀ (∫ x, ρA x) := by
    unfold outerConst
    positivity
  exact slip_algebra (le_of_lt hlam₁) hw₁ (abs_nonneg _)
    (le_max_right _ _) hC hEb houter htri'

end MagneticThreshold

end
