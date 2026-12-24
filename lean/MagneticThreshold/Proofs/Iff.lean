/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.SqueezeState
public import MagneticThreshold.Proofs.SqueezeEnergy
public import MagneticThreshold.Proofs.Outer

/-! # Theorem 6: when is the energy bounded below? -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem volume_real_ball_plane {r : ℝ} (hr : 0 < r) : volume.real (Metric.ball (0 : E2) r) = Real.pi * r ^ 2 := by
  simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le, hr.le]; ring

theorem gravEnergy_eq_neg_abs {G : ℝ} (hG : 0 < G) (ρ : E3 → ℝ) : gravEnergy G ρ = -|gravEnergy G ρ| := by
  rw [abs_gravEnergy hG, gravEnergy]; ring

/-- If the lines near the origin are loaded above the threshold, in the sense of density, the energy has no lower bound. -/
theorem energy_unbounded_of_density {G B₀ lam₁ Λ : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) (hlam : 1 < lam₁) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ)
    (hmm : Measurable m) (hm : Integrable m) {S : Set E2} (hS : MeasurableSet S) (hlow : ∀ ξ ∈ S, lam₁ * muCrit G ≤ m ξ) (hup : ∀ ξ ∈ S, m ξ ≤ Λ)
    (hdens : Tendsto (fun r : ℝ => volume.real (S ∩ Metric.ball (0 : E2) r) / volume.real (Metric.ball (0 : E2) r)) (𝓝[>] 0) (𝓝 1)) (C : ℝ) :
    ∃ ρ B, InLoadClass B₀ m ρ B ∧ stateEnergy G B₀ ρ B < C := by
  -- the constants
  set κ := lam₁ ^ 2 with hκ
  have hκ1 : 1 < κ := by rw [hκ]; nlinarith
  set e := (κ - 1) / (4 * κ) with he
  have he0 : 0 < e := div_pos (by linarith) (by linarith)
  have he1 : e < 1 / 4 := by rw [he, div_lt_iff₀ (by linarith)]; linarith
  have hκe : κ * e = (κ - 1) / 4 := by rw [he]; field_simp
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ : ℝ, 0 < δ ∧ volume.real (Metric.ball (0 : E2) δ) - volume.real (S ∩ Metric.ball (0 : E2) δ) ≤ e / 8 * (Real.pi * δ ^ 2) := by
    have h1 := hdens.eventually (Ioi_mem_nhds (show 1 - e / 8 < 1 by linarith))
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    have hδ : 0 < δ := h3
    refine ⟨δ, hδ, ?_⟩
    rw [volume_real_ball_plane hδ] at h2 ⊢
    have h4 : 0 < Real.pi * δ ^ 2 := by positivity
    have h5 : 1 - e / 8 < volume.real (S ∩ Metric.ball (0 : E2) δ) / (Real.pi * δ ^ 2) := h2
    rw [lt_div_iff₀ h4] at h5
    linarith
  obtain ⟨χ, hχ⟩ := exists_switch hδ
  obtain ⟨C₁, hC₁⟩ := squeezeField_energy hB₀ hδ hχ
  set P := δ ^ 2 * B₀ / 2 with hP
  have hP0 : 0 < P := by positivity
  set a := min (δ * e / 16) (P ^ 2 * (κ - 1) / (8 * (|C₁ - C| + 1))) with ha
  have ha0 : 0 < a := lt_min (by positivity) (div_pos (mul_pos (by positivity) (by linarith)) (by positivity))
  have ha1 : a ≤ δ * e / 16 := min_le_left _ _
  have ha2 : a ≤ P ^ 2 * (κ - 1) / (8 * (|C₁ - C| + 1)) := min_le_right _ _
  have haδ : a < δ / 4 := by nlinarith
  set ε := e / 8 * a with hε
  have hε0 : 0 < ε := by positivity
  have hεa : ε ≤ a := by rw [hε]; nlinarith
  obtain ⟨ρ, hclass, hlowb⟩ := squeezed_state hG hB₀ hδ ha0 haδ hε0 hεa (by linarith : 0 < lam₁) hχ hm₀ hmm hm
    (hS.inter Metric.isOpen_ball.measurableSet) inter_subset_right (fun ξ hξ => hlow ξ hξ.1) (fun ξ hξ => hup ξ hξ.1)
  refine ⟨ρ, _, hclass, ?_⟩
  have hρ := hclass.1
  have hμ : 0 < muCrit G := by unfold muCrit; positivity
  have hsG : 0 < √G := Real.sqrt_pos.2 hG
  have hsG2 : √G ^ 2 = G := Real.sq_sqrt hG.le
  have hPμ : √G * muCrit G * B₀ * (Real.pi * δ ^ 2) = P := by
    rw [muCrit, hP]; have := Real.pi_pos.ne'; field_simp
  -- the lower bound of the integral
  set I := ∫ x, ρ x * discPot a ε x with hI
  have hIlow : lam₁ * muCrit G * B₀ * (Real.pi * δ ^ 2) * (1 - e) / (2 * a) ≤ I := by
    refine le_trans ?_ hlowb
    have hτ : a + 2 * ε = a * (1 + e / 4) := by rw [hε]; ring
    rw [hτ]
    have hs : a * (1 + e / 4) / δ ≤ e / 8 := by
      rw [div_le_iff₀ hδ]; nlinarith
    have hs0 : 0 ≤ a * (1 + e / 4) / δ := by positivity
    set s := a * (1 + e / 4) / δ with hsdef
    have h1 : Real.pi * δ ^ 2 / 2 * ((1 - e) * (1 + e / 4)) ≤
        Real.pi * δ ^ 2 / 2 * (1 - s) ^ 2 - (volume.real (Metric.ball (0 : E2) δ) - volume.real (S ∩ Metric.ball (0 : E2) δ)) := by
      have h2 : (1 - e) * (1 + e / 4) + e / 4 ≤ (1 - s) ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.pi * δ ^ 2 / 2)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam₁ * muCrit G * B₀ / (a * (1 + e / 4)))
    refine le_trans (le_of_eq ?_) h4
    field_simp
  -- the trial function
  set k := lam₁ * √G * P with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨-, hps⟩ := discField_smooth ha0 hε0
  have hvs : ContDiff ℝ ∞ (fun x => k * discPot a ε x) := contDiff_const.mul hps
  have hvd : ∀ x, fderiv ℝ (fun x => k * discPot a ε x) x = k • fderiv ℝ (discPot a ε) x := fun x =>
    fderiv_const_mul (hps.differentiable (by simp) x) k
  obtain ⟨Cp, hCp⟩ := discPot_decay ha0 hε0
  have hdir : HasDirichletGrad (fun x => k * discPot a ε x) (gradient fun x => k * discPot a ε x) := by
    refine hasDirichletGrad_of_decay (hvs.of_le (by exact_mod_cast le_top)) (C := k * Cp) fun x => ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_pos hk0, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hCp x).1 hk0.le
    · rw [hvd, norm_smul, Real.norm_of_nonneg hk0.le, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hCp x).2 hk0.le
  have hgn : ∀ x, ‖gradient (fun x => k * discPot a ε x) x‖ = k * ‖fderiv ℝ (discPot a ε) x‖ := by
    intro x
    rw [gradient, LinearIsometryEquiv.norm_map, hvd, norm_smul, Real.norm_of_nonneg hk0.le]
  have hgc : Continuous (gradient fun x => k * discPot a ε x) :=
    (InnerProductSpace.toDual ℝ E3).symm.continuous.comp (hvs.continuous_fderiv (by simp))
  have htrial := gravEnergy_trial hG hρ.integrable hρ.memLp hdir hvs.continuous.aestronglyMeasurable hgc.aestronglyMeasurable
  have e1 : ∫ x, ρ x * (k * discPot a ε x) = k * I := by
    rw [hI, ← integral_const_mul]; congr 1; funext x; ring
  have e2 : ∫ x, ‖gradient (fun x => k * discPot a ε x) x‖ ^ 2 ≤ k ^ 2 * (2 * Real.pi / a) := by
    simp only [hgn, mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (discField_energy ha0 hε0).2.2 (by positivity)
  rw [e1] at htrial
  have e3 : 1 / (8 * Real.pi * G) * ∫ x, ‖gradient (fun x => k * discPot a ε x) x‖ ^ 2 ≤ κ * P ^ 2 / (4 * a) := by
    refine (mul_le_mul_of_nonneg_left e2 (by positivity)).trans (le_of_eq ?_)
    rw [hk, mul_pow, mul_pow, hsG2]
    have := Real.pi_pos.ne'
    field_simp
    ring
  have e4 : κ * P ^ 2 * (1 - e) / (2 * a) ≤ k * I := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hIlow hk0.le)
    have : lam₁ * √G * P * (lam₁ * muCrit G * B₀ * (Real.pi * δ ^ 2) * (1 - e) / (2 * a)) =
        lam₁ ^ 2 * P * (√G * muCrit G * B₀ * (Real.pi * δ ^ 2)) * (1 - e) / (2 * a) := by ring
    rw [hk, this, hPμ, hκ]; ring
  have e5 := hC₁ a ε ha0 hε0
  rw [stateEnergy, gravEnergy_eq_neg_abs hG]
  have e6 : |C₁ - C| + 1 ≤ P ^ 2 * (κ - 1) / (8 * a) := by
    rw [le_div_iff₀ (by positivity)] at ha2 ⊢
    linarith
  have e7 : P ^ 2 / (4 * a) - κ * P ^ 2 * (1 - e) / (2 * a) + κ * P ^ 2 / (4 * a) = -(P ^ 2 * (κ - 1) / (8 * a)) := by
    have : P ^ 2 / (4 * a) - κ * P ^ 2 * (1 - e) / (2 * a) + κ * P ^ 2 / (4 * a) = P ^ 2 / (4 * a) * (1 - κ + 2 * (κ * e)) := by
      field_simp; ring
    rw [this, hκe]; field_simp; ring
  linarith [le_abs_self (C₁ - C)]

/-- The class and the energy under a horizontal shift. -/
theorem loadClass_shift {G B₀ : ℝ} {m : E2 → ℝ} (ξ₀ : E2) {ρ : E3 → ℝ} {B : E3 → E3} (h : InLoadClass B₀ (fun ξ => m (ξ + ξ₀)) ρ B) :
    ∃ ρ' B', InLoadClass B₀ m ρ' B' ∧ stateEnergy G B₀ ρ' B' = stateEnergy G B₀ ρ B := by
  obtain ⟨hρ, X, Y, hX, hY, h₁, h₂, ⟨R, h₃⟩, hB, Ψ, hΨ, hload⟩ := h
  set c : E3 := overPoint ξ₀ 0 with hc
  have hmp : MeasurePreserving (fun x : E3 => x - c) volume volume := measurePreserving_sub_right volume c
  have hfd : ∀ a, fderiv ℝ (fun a => X (a - c) + c) a = fderiv ℝ X (a - c) := by
    intro a
    rw [fderiv_add_const, fderiv_comp_sub]
  refine ⟨fun x => ρ (x - c), fun x => B (x - c), ⟨⟨fun x => hρ.nonneg _, hρ.integrable.comp_sub_right c, hρ.memLp.comp_measurePreserving hmp⟩,
    fun a => X (a - c) + c, fun a => Y (a - c) + c, (hX.comp (contDiff_id.sub contDiff_const)).add contDiff_const,
    (hY.comp (contDiff_id.sub contDiff_const)).add contDiff_const, ?_, ?_, ⟨R + ‖c‖, ?_⟩, ?_, fun s x => Ψ s (x - c) + c, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a; simp only [add_sub_cancel_right]; rw [h₁, sub_add_cancel]
  · intro a; simp only [add_sub_cancel_right]; rw [h₂, sub_add_cancel]
  · intro a ha
    have h4 : R ≤ ‖a - c‖ := by have := norm_sub_norm_le a c; linarith
    simp only [h₃ _ h4, sub_add_cancel]
  · intro a
    simp only [add_sub_cancel_right]
    rw [hfd, hB]
  · intro x; simp only [hΨ.zero, sub_add_cancel]
  · intro s x
    have := (hΨ.deriv s (x - c)).add_const c
    simpa only [add_sub_cancel_right] using this
  · have h5 : ∀ᵐ ξ : E2, massPerFlux ρ Ψ (X (overPoint (ξ - ξ₀) 0)) = ENNReal.ofReal (m (ξ - ξ₀ + ξ₀)) :=
      (measurePreserving_sub_right volume ξ₀).quasiMeasurePreserving.ae hload
    filter_upwards [h5] with ξ hξ
    rw [sub_add_cancel] at hξ
    rw [← hξ]
    have h6 : overPoint ξ 0 - c = overPoint (ξ - ξ₀) 0 := by
      rw [hc]; refine e3_ext ?_ ?_ ?_ <;> simp [overPoint]
    simp only [massPerFlux, add_sub_cancel_right, h6]
  · have h7 : ∀ x, gravField G (fun x => ρ (x - c)) x = gravField G ρ (x - c) := by
      intro x
      unfold gravField
      congr 1
      rw [← integral_sub_right_eq_self (fun y => (ρ y / ‖x - c - y‖ ^ 3) • (x - c - y)) c]
      simp only [sub_sub_sub_cancel_right]
    unfold stateEnergy magEnergy gravEnergy
    simp only [h7]
    rw [integral_sub_right_eq_self (fun x => ‖gravField G ρ x‖ ^ 2) c, integral_sub_right_eq_self (fun x => ‖B x - B₀ • ez‖ ^ 2) c]

/-- The class depends on `m` only up to a null set. -/
theorem loadClass_congr {B₀ : ℝ} {m m' : E2 → ℝ} (hmm : m =ᵐ[volume] m') {ρ : E3 → ℝ} {B : E3 → E3} (h : InLoadClass B₀ m ρ B) :
    InLoadClass B₀ m' ρ B := by
  obtain ⟨hρ, X, Y, hX, hY, h₁, h₂, h₃, hB, Ψ, hΨ, hload⟩ := h
  refine ⟨hρ, X, Y, hX, hY, h₁, h₂, h₃, hB, Ψ, hΨ, ?_⟩
  filter_upwards [hload, hmm] with ξ h4 h5
  rw [h4, h5]

theorem norm_ez_eq_one : ‖ez‖ = 1 := by
  have h := e3_norm_sq ez
  have h2 : ‖ez‖ ^ 2 = 1 := by rw [h]; simp [ez]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The bound from below when no line is loaded above the threshold. -/
theorem stateEnergy_ge {G B₀ : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ) (hm : Integrable m)
    (hk : ∀ᵐ ξ, m ξ ≤ muCrit G) {ρ : E3 → ℝ} {B : E3 → E3} (hcl : InLoadClass B₀ m ρ B) :
    -(√2 * G ^ (3 / 4 : ℝ) * √B₀ * (B₀ * ∫ ξ, m ξ) ^ (3 / 2 : ℝ)) ≤ stateEnergy G B₀ ρ B := by
  have hμ : 0 < muCrit G := by unfold muCrit; positivity
  have hsG : 0 < √G := Real.sqrt_pos.2 hG
  obtain ⟨hb, h', hh', hle⟩ := loadClass_loading hG hB₀ hk hμ.le hcl
  have h1 : 2 * Real.pi * G * muCrit G = √G * 1 := by
    have h2 : √G * √G = G := Real.mul_self_sqrt hG.le
    have := Real.pi_pos.ne'
    unfold muCrit
    field_simp
    nlinarith
  rw [h1] at hle
  have h3 : IsLoading G ρ (fun x => (fun _ : E3 => B₀ • ez) x + (fun x => B x - B₀ • ez) x) h' := by
    simpa only [add_sub_cancel] using hh'
  have h4 := prove_theorem_outer hG zero_le_one hB₀.le (Bext := fun _ => B₀ • ez) (b := fun x => B x - B₀ • ez)
    aestronglyMeasurable_const (Eventually.of_forall fun x => by rw [norm_smul, norm_ez_eq_one, mul_one, Real.norm_of_nonneg hB₀.le]) hb hcl.1 h3 hle
  rw [loadClass_mass hB₀ hm₀ hm hcl, outerConst] at h4
  rw [stateEnergy, gravEnergy_eq_neg_abs hG]
  norm_num at h4 ⊢
  linarith

/-- If a set of lines of positive measure is loaded above the threshold, the energy has no lower bound. -/
theorem energy_unbounded {G B₀ : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ) (hm : Integrable m)
    (hcon : ¬ ∀ᵐ ξ, m ξ ≤ muCrit G) (C : ℝ) : ∃ ρ B, InLoadClass B₀ m ρ B ∧ stateEnergy G B₀ ρ B < C := by
  have hμ : 0 < muCrit G := by unfold muCrit; positivity
  -- a measurable representative
  have hmk := hm.aestronglyMeasurable.aemeasurable
  set m' : E2 → ℝ := fun ξ => max (hmk.mk m ξ) 0 with hm'
  have hm'm : Measurable m' := hmk.measurable_mk.max measurable_const
  have hm'0 : ∀ ξ, 0 ≤ m' ξ := fun ξ => le_max_right _ _
  have hae : m' =ᵐ[volume] m := by
    filter_upwards [hmk.ae_eq_mk] with ξ hξ
    rw [hm']; simp only [← hξ]; exact max_eq_left (hm₀ ξ)
  have hm'i : Integrable m' := hm.congr hae.symm
  -- a set of positive measure
  set S : ℕ → Set E2 := fun n => {ξ | (1 + 1 / ((n : ℝ) + 1)) * muCrit G ≤ m' ξ ∧ m' ξ ≤ n} with hSdef
  have hSm : ∀ n, MeasurableSet (S n) := fun n => (measurableSet_le measurable_const hm'm).inter (measurableSet_le hm'm measurable_const)
  obtain ⟨n, hn⟩ : ∃ n, volume (S n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hcon
    have h1 : ∀ᵐ ξ : E2, ∀ n, ξ ∉ S n := ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hall n)
    filter_upwards [h1, hae] with ξ h2 h3
    rw [← h3]
    by_contra h4
    rw [not_le] at h4
    obtain ⟨n₁, hn₁⟩ := exists_nat_ge (m' ξ)
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (show 0 < (m' ξ - muCrit G) / muCrit G from div_pos (by linarith) hμ)
    apply h2 (max n₁ n₂)
    constructor
    · have h5 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) ≤ 1 / ((n₂ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
        linarith
      have h6 := h5.trans hn₂.le
      rw [le_div_iff₀ hμ] at h6
      linarith
    · have : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      exact hn₁.trans this
  -- a point of density
  have hne : (ae (volume.restrict (S n))).NeBot := ae_neBot.2 (by rw [Ne, Measure.restrict_eq_zero]; exact hn)
  obtain ⟨ξ₀, hξ₀⟩ := (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure E2) (S n)).exists
  have hdens : Tendsto (fun r : ℝ => volume.real ((fun ξ => ξ + ξ₀) ⁻¹' S n ∩ Metric.ball (0 : E2) r) / volume.real (Metric.ball (0 : E2) r))
      (𝓝[>] 0) (𝓝 1) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hξ₀
    rw [ENNReal.toReal_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    have hpre : (fun ξ : E2 => ξ + ξ₀) ⁻¹' S n ∩ Metric.ball (0 : E2) r = (fun ξ : E2 => ξ + ξ₀) ⁻¹' (S n ∩ Metric.ball ξ₀ r) := by
      ext ξ; simp [Metric.mem_ball, dist_eq_norm]
    have h2 : volume ((fun ξ : E2 => ξ + ξ₀) ⁻¹' S n ∩ Metric.ball (0 : E2) r) = volume (S n ∩ Metric.ball ξ₀ r) := by
      rw [hpre, measure_preimage_add_right]
    have h3 : volume (S n ∩ Metric.closedBall ξ₀ r) = volume (S n ∩ Metric.ball ξ₀ r) := by
      apply le_antisymm _ (measure_mono (inter_subset_inter_right _ Metric.ball_subset_closedBall))
      have h4 : S n ∩ Metric.closedBall ξ₀ r ⊆ (S n ∩ Metric.ball ξ₀ r) ∪ Metric.sphere ξ₀ r := by
        rintro ξ ⟨h5, h6⟩
        rcases (Metric.mem_closedBall.1 h6).lt_or_eq with h7 | h7
        · exact Or.inl ⟨h5, h7⟩
        · exact Or.inr h7
      refine (measure_mono h4).trans ((measure_union_le _ _).trans ?_)
      rw [Measure.addHaar_sphere, add_zero]
    have h4 : volume (Metric.closedBall ξ₀ r) = volume (Metric.ball (0 : E2) r) := by
      rw [Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball_center]
    simp only [Function.comp, Measure.real]
    rw [h3, h4, ENNReal.toReal_div, h2]
  have hlam : 1 < 1 + 1 / ((n : ℝ) + 1) := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hsm : Measurable fun ξ : E2 => ξ + ξ₀ := measurable_add_const ξ₀
  obtain ⟨ρ, B, hcl, hlt⟩ := energy_unbounded_of_density hG hB₀ hlam (m := fun ξ => m' (ξ + ξ₀)) (fun ξ => hm'0 _) (hm'm.comp hsm)
    (hm'i.comp_add_right ξ₀) (hsm (hSm n)) (fun ξ hξ => hξ.1) (Λ := n) (fun ξ hξ => hξ.2) hdens C
  obtain ⟨ρ', B', hcl', heq⟩ := loadClass_shift (G := G) ξ₀ hcl
  exact ⟨ρ', B', loadClass_congr hae hcl', by rw [heq]; exact hlt⟩

theorem prove_theorem_iff {G B₀ : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ) (hm : Integrable m) :
    (BddBelow {e : ℝ | ∃ ρ B, InLoadClass B₀ m ρ B ∧ e = stateEnergy G B₀ ρ B} ↔ ∀ᵐ ξ, m ξ ≤ muCrit G) ∧
    (BddBelow {e : ℝ | ∃ ρ B, InLoadClass B₀ m ρ B ∧ e = stateEnergy G B₀ ρ B} → ∀ ρ B, InLoadClass B₀ m ρ B →
      -(√2 * G ^ (3 / 4 : ℝ) * √B₀ * (B₀ * ∫ ξ, m ξ) ^ (3 / 2 : ℝ)) ≤ stateEnergy G B₀ ρ B) ∧
    ∀ ρ B, InLoadClass B₀ m ρ B → ∫ x, ρ x = B₀ * ∫ ξ, m ξ := by
  have hiff : BddBelow {e : ℝ | ∃ ρ B, InLoadClass B₀ m ρ B ∧ e = stateEnergy G B₀ ρ B} → ∀ᵐ ξ, m ξ ≤ muCrit G := by
    rintro ⟨C, hC⟩
    by_contra hcon
    obtain ⟨ρ, B, hcl, hlt⟩ := energy_unbounded hG hB₀ hm₀ hm hcon C
    exact absurd (hC ⟨ρ, B, hcl, rfl⟩) (not_le.2 hlt)
  refine ⟨⟨hiff, fun hk => ⟨-(√2 * G ^ (3 / 4 : ℝ) * √B₀ * (B₀ * ∫ ξ, m ξ) ^ (3 / 2 : ℝ)), ?_⟩⟩, fun hb ρ B hcl =>
    stateEnergy_ge hG hB₀ hm₀ hm (hiff hb) hcl, fun ρ B hcl => loadClass_mass hB₀ hm₀ hm hcl⟩
  rintro e ⟨ρ, B, hcl, rfl⟩
  exact stateEnergy_ge hG hB₀ hm₀ hm hk hcl


end MagneticThreshold

end
