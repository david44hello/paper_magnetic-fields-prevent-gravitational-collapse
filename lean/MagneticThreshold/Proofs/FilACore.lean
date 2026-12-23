/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass
public import MagneticThreshold.Proofs.FilAMargin
public import MagneticThreshold.Proofs.FilAScale
public import MagneticThreshold.Proofs.FilASplit
public import MagneticThreshold.Proofs.FilASmall
public import MagneticThreshold.Proofs.FilANonIso
public import MagneticThreshold.Proofs.FilAIso
public import MagneticThreshold.Proofs.FilAField
public import MagneticThreshold.Proofs.FilACircle
public import MagneticThreshold.Proofs.FilAQ
public import MagneticThreshold.Proofs.FilAThermal

/-! # Step 10: the sum -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem iso_pointwise {G cs B₀ δ m₀ sm : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {μ : ℝ → ℝ}
    (hmargin : ∀ p q : ℝ, p ≤ q →
      G * bundleMass μ p q ^ 2 ≤ (1 - δ) * ((q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q))
    {ρ : E2 → ℝ} {B X Y : E2 → E2} (h : IsFilament B₀ μ ρ B X Y) (hm₀ : 0 < m₀) (hm₁ : G * m₀ ≤ cs ^ 2)
    {s₀ : E2 → ℝ} (hs : IsScale (massMeasure ρ) m₀ sm s₀) (x : E2) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), Iso (massMeasure ρ) m₀ (δ / 8) s₀ x s →
      ENNReal.ofReal (dm (massMeasure ρ) x s / s) ≤ ENNReal.ofReal ((2 - δ) * cs ^ 2 / G * (1 / s)) +
        ENNReal.ofReal ((1 - δ) / (8 * Real.pi * G)) * (ENNReal.ofReal (1 / dm (massMeasure ρ) x (s / 4)) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖B (x + pol s θ)‖ ^ 2 * s)) := by
  have := massMeasure_finite h.nonneg h.integrable
  obtain ⟨K, hK⟩ := lineLabel_lipschitz B₀ h.deformation
  have hc := circle_bound hK (fun y => norm_nonneg (B y)) (field_bound h.deformation h.field) x
  filter_upwards [hc, ae_restrict_mem measurableSet_Ioi] with s hcirc hs0 hiso
  have hs0 : 0 < s := hs0
  obtain ⟨w₁, hw₁, w₂, hw₂, hk⟩ := iso_scale hG hδ hmargin h x hs0
  have hJ := hcirc w₁ hw₁ w₂ hw₂
  obtain ⟨h1, h2, h3⟩ := hiso
  have h4 := hs.lt_mass x s h1 h2.le
  have h5 : dm (massMeasure ρ) x s ≤ dm (massMeasure ρ) x (4 * s) := dm_mono _ x (by linarith)
  set m' := dm (massMeasure ρ) x (s / 4)
  set ms := dm (massMeasure ρ) x s
  set D := (lineLabel B₀ Y w₁ - lineLabel B₀ Y w₂) ^ 2 with hD
  have hD0 : 0 ≤ D := sq_nonneg _
  have hm' : 0 < m' := by nlinarith
  have hpi := Real.pi_pos
  have key : ms / s ≤ (2 - δ) * cs ^ 2 / G * (1 / s) + (1 - δ) / (8 * Real.pi * G) * (1 / m' * (2 * D / (Real.pi * s))) := by
    have e1 : G * m' ≤ (1 - δ) * (D / (4 * Real.pi ^ 2 * m') + 2 * cs ^ 2) := by
      have e2 : (1 - δ) * (D / (4 * Real.pi ^ 2 * m') + 2 * cs ^ 2) =
          (1 - δ) * (D / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * m') / m' := by field_simp
      rw [e2, le_div_iff₀ hm']
      calc G * m' * m' = G * m' ^ 2 := by ring
        _ ≤ _ := hk
    have e3 : G * ms ≤ (1 - δ) * (D / (4 * Real.pi ^ 2 * m')) + (2 - δ) * cs ^ 2 := by
      have e4 : G * ms ≤ G * m' + δ / 8 * (G * m₀) := by nlinarith
      have e5 : δ / 8 * (G * m₀) ≤ δ / 8 * cs ^ 2 := by gcongr
      nlinarith [sq_nonneg cs]
    have e6 : (2 - δ) * cs ^ 2 / G * (1 / s) + (1 - δ) / (8 * Real.pi * G) * (1 / m' * (2 * D / (Real.pi * s))) =
        ((1 - δ) * (D / (4 * Real.pi ^ 2 * m')) + (2 - δ) * cs ^ 2) / (G * s) := by
      field_simp
      ring
    rw [e6, div_le_div_iff₀ hs0 (by positivity)]
    calc ms * (G * s) = G * ms * s := by ring
      _ ≤ _ := by gcongr
  refine (ENNReal.ofReal_le_ofReal key).trans (ENNReal.ofReal_add_le.trans (add_le_add_right ?_ _))
  rw [ENNReal.ofReal_mul (by have : 0 ≤ 1 - δ := by linarith
                             positivity), ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- The scales above `s₀`. -/
theorem large_scales {G cs B₀ δ m₀ sm : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) {μ : ℝ → ℝ}
    (hmargin : ∀ p q : ℝ, p ≤ q →
      G * bundleMass μ p q ^ 2 ≤ (1 - δ) * ((q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q))
    {ρ : E2 → ℝ} {B X Y : E2 → E2} (h : IsFilament B₀ μ ρ B X Y) (hm₀ : 0 < m₀) (hm₁ : G * m₀ ≤ cs ^ 2)
    {s₀ : E2 → ℝ} (hs : IsScale (massMeasure ρ) m₀ sm s₀) :
    ∫⁻ x, (∫⁻ s in Ioo (s₀ x) 1, ENNReal.ofReal (dm (massMeasure ρ) x s / s)) ∂(massMeasure ρ) ≤
      ENNReal.ofReal ((2 - δ) * cs ^ 2 / G * (∫ x, ρ x * Real.log (1 / s₀ x)) +
        (1 - δ) / (8 * Real.pi * G) * ((1 + δ / 8) / (1 - δ / 8) * (∫ x, ‖B x - B₀ • ey‖ ^ 2) +
          (1 + 1 / (δ / 8)) * B₀ ^ 2 * (Real.pi * (∫ x, ρ x) / ((1 - δ / 8) * m₀))) +
        (∫ x, ρ x) * ((∫ x, ρ x) * ((∫ x, ρ x) * Real.log 16) / (δ / 8 * m₀))) := by
  have hfin := massMeasure_finite h.nonneg h.integrable
  set ν := massMeasure ρ with hν
  have hMu : ν.real univ = ∫ x, ρ x := by rw [hν, massMeasure_real h.nonneg h.integrable MeasurableSet.univ, setIntegral_univ]
  have hM0 : 0 ≤ ∫ x, ρ x := integral_nonneg h.nonneg
  have hQ := field_energy_bound ν (B₀ := B₀) hm₀ (by positivity : 0 < δ / 8) (by linarith) hs h.field_sq
  rw [hMu] at hQ
  set c₁ := (2 - δ) * cs ^ 2 / G with hc₁
  have hc₁0 : 0 ≤ c₁ := by have : 0 ≤ 2 - δ := by linarith
                           positivity
  set c₂ := (1 - δ) / (8 * Real.pi * G) with hc₂
  have hc₂0 : 0 ≤ c₂ := by have : 0 ≤ 1 - δ := by linarith
                           have := Real.pi_pos
                           positivity
  set Q := (1 + δ / 8) / (1 - δ / 8) * (∫ x, ‖B x - B₀ • ey‖ ^ 2) +
          (1 + 1 / (δ / 8)) * B₀ ^ 2 * (Real.pi * (∫ x, ρ x) / ((1 - δ / 8) * m₀)) with hQdef
  have hQ0 : 0 ≤ Q := by
    have h1 : 0 < 1 - δ / 8 := by linarith
    have h2 : 0 ≤ ∫ x, ‖B x - B₀ • ey‖ ^ 2 := integral_nonneg fun x => by positivity
    have := Real.pi_pos
    positivity
  set N := (∫ x, ρ x) * ((∫ x, ρ x) * Real.log 16) / (δ / 8 * m₀) with hN
  have hN0 : 0 ≤ N := by
    have : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    positivity
  have hpos : ∀ x, 0 < s₀ x := fun x => hs.sm_pos.trans_le (hs.sm_le x)
  have hlog0 : ∀ x, 0 ≤ Real.log (1 / s₀ x) := fun x =>
    Real.log_nonneg (by rw [le_div_iff₀ (hpos x)]; simpa using hs.le_one x)
  have hlogm : Measurable fun x => Real.log (1 / s₀ x) := Real.measurable_log.comp (hs.lip.continuous.measurable.const_div 1)
  let Kf : E2 → ℝ≥0∞ := fun x => ∫⁻ s in {s | Iso ν m₀ (δ / 8) s₀ x s}, ENNReal.ofReal (1 / dm ν x (s / 4)) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖B (x + pol s θ)‖ ^ 2 * s)
  have hx : ∀ x, ∫⁻ s in Ioo (s₀ x) 1, ENNReal.ofReal (dm ν x s / s) ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (Real.log (1 / s₀ x)) + (ENNReal.ofReal c₂ * Kf x + ENNReal.ofReal N) := by
    intro x
    have hisoS := measurableSet_iso ν m₀ (δ / 8) s₀ x
    have hsub : Ioo (s₀ x) 1 ⊆ {s | Iso ν m₀ (δ / 8) s₀ x s} ∪ (Ioo (s₀ x) 1 ∩ {s | ¬ Iso ν m₀ (δ / 8) s₀ x s}) := by
      intro s hs'
      by_cases hi : Iso ν m₀ (δ / 8) s₀ x s
      · exact Or.inl hi
      · exact Or.inr ⟨hs', hi⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [← add_assoc]
    refine add_le_add ?_ ?_
    · have hpt := iso_pointwise hG hcs hδ0 hδ hmargin h hm₀ hm₁ hs x
      have hsub2 : {s | Iso ν m₀ (δ / 8) s₀ x s} ⊆ Ioi 0 := fun s hs' => (hpos x).trans hs'.1
      have hpt2 := ae_restrict_of_ae_restrict_of_subset hsub2 hpt
      have hle : ∫⁻ s in {s | Iso ν m₀ (δ / 8) s₀ x s}, ENNReal.ofReal (dm ν x s / s) ≤
          ∫⁻ s in {s | Iso ν m₀ (δ / 8) s₀ x s}, (ENNReal.ofReal (c₁ * (1 / s)) + ENNReal.ofReal c₂ *
            (ENNReal.ofReal (1 / dm ν x (s / 4)) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖B (x + pol s θ)‖ ^ 2 * s))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hpt2, ae_restrict_mem hisoS] with s h1 h2 using h1 h2
      refine hle.trans ?_
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add ?_ le_rfl
      have hsub3 : {s | Iso ν m₀ (δ / 8) s₀ x s} ⊆ Ioc (s₀ x) 1 := fun s hs' => ⟨hs'.1, hs'.2.1.le⟩
      refine (lintegral_mono_set hsub3).trans ?_
      have hval := lintegral_one_div (hpos x) (hs.le_one x)
      rw [← hval, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun s => (ENNReal.ofReal_mul hc₁0).le
    · have hn := noniso_bound ν hm₀ (by positivity : 0 < δ / 8) hs x
      rwa [hMu] at hn
  refine (lintegral_mono hx).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
    lintegral_mass h.nonneg h.integrable hlog0 hlogm.aemeasurable (integrable_log_scale h.nonneg h.integrable hs),
    massMeasure_univ h.nonneg h.integrable, ← ENNReal.ofReal_mul hc₁0, ← ENNReal.ofReal_mul hN0]
  have hL0 : 0 ≤ ∫ x, ρ x * Real.log (1 / s₀ x) := integral_nonneg fun x => mul_nonneg (h.nonneg x) (hlog0 x)
  have hstep : ENNReal.ofReal c₂ * ∫⁻ x, Kf x ∂ν ≤ ENNReal.ofReal (c₂ * Q) := by
    rw [ENNReal.ofReal_mul hc₂0]
    exact mul_le_mul_right hQ _
  refine (add_le_add le_rfl (add_le_add hstep le_rfl)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

theorem total_mass {B₀ : ℝ} {μ : ℝ → ℝ} (hμ : Integrable μ) {ρ : E2 → ℝ} {B X Y : E2 → E2} (h : IsFilament B₀ μ ρ B X Y) :
    ∫ x, ρ x = ∫ s, μ s := by
  obtain ⟨K, hK⟩ := lineLabel_lipschitz B₀ h.deformation
  have hc := hK.continuous
  let A : ℕ → Set E2 := fun n => {x | lineLabel B₀ Y x ∈ Icc (-(n : ℝ)) n}
  have hA : ∀ n, MeasurableSet (A n) := fun n => (isClosed_Icc.preimage hc).measurableSet
  have hmono : Monotone A := fun n k hnk x hx => by
    have : (n : ℝ) ≤ k := by exact_mod_cast hnk
    exact ⟨by have := hx.1; linarith, by have := hx.2; linarith⟩
  have hU : ⋃ n, A n = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |lineLabel B₀ Y x|
    exact ⟨n, abs_le.1 hn⟩
  have h1 : Tendsto (fun n => ∫ x in A n, ρ x) atTop (𝓝 (∫ x, ρ x)) := by
    have := tendsto_setIntegral_of_monotone hA hmono (f := ρ) (μ := volume) h.integrable.integrableOn
    rwa [hU, setIntegral_univ] at this
  have h2 : Tendsto (fun n : ℕ => ∫ s in (-(n : ℝ))..n, μ s) atTop (𝓝 (∫ s, μ s)) :=
    intervalIntegral_tendsto_integral hμ (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (h.load _ _ (by have : (0 : ℝ) ≤ n := n.cast_nonneg
                        linarith)).symm

/-- The arithmetic of the sum. -/
theorem sum_bound {G cs Pe δ m₀ M a Λ E L A I T W N v lm la l4 : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hm₁ : G * m₀ ≤ cs ^ 2) (ha2 : cs ^ 2 * m₀ / a ≤ Pe) (ha3 : 2 * Real.pi * M / a ≤ δ * m₀ / 2)
    (hE0 : 0 ≤ E) (hI0 : 0 ≤ I) (hA0 : 0 ≤ A) (hΛ0 : 0 ≤ Λ)
    (hT : E + 2 * L + M * lm - M * la - (M * (2 * Real.pi * Λ + Real.pi) + m₀ * A) / a ≤ T)
    (hP : -W ≤ m₀ * (E + 7 * M) + ((2 - δ) * cs ^ 2 / G * L + (1 - δ) / (8 * Real.pi * G) * ((1 + δ / 8) / (1 - δ / 8) * I + v) + N))
    (hL : m₀ * (Λ - l4) ≤ L) :
    δ * cs ^ 2 * m₀ / 2 * Λ - (δ * cs ^ 2 * m₀ * l4 - cs ^ 2 * (M * lm) + cs ^ 2 * (M * la) + cs ^ 2 * (M * Real.pi / a) +
      7 * (G * m₀) * M + G * ((1 - δ) / (8 * Real.pi * G) * v + N)) ≤ cs ^ 2 * T + Pe * A + 1 / (8 * Real.pi) * I + G * W := by
  have hpi := Real.pi_pos
  have h1d : 0 < 1 - δ / 8 := by linarith
  have hcoef : (1 - δ) * ((1 + δ / 8) / (1 - δ / 8)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one h1d]
    nlinarith
  have hGW : -(G * W) ≤ G * m₀ * (E + 7 * M) + (2 - δ) * cs ^ 2 * L + 1 / (8 * Real.pi) * I +
      G * ((1 - δ) / (8 * Real.pi * G) * v + N) := by
    have h1 := mul_le_mul_of_nonneg_left hP hG.le
    have h3 : G * ((2 - δ) * cs ^ 2 / G * L) = (2 - δ) * cs ^ 2 * L := by field_simp
    have h4 : G * ((1 - δ) / (8 * Real.pi * G) * ((1 + δ / 8) / (1 - δ / 8) * I + v)) =
        (1 - δ) * ((1 + δ / 8) / (1 - δ / 8)) * (1 / (8 * Real.pi) * I) + G * ((1 - δ) / (8 * Real.pi * G) * v) := by
      field_simp
    have h5 : (1 - δ) * ((1 + δ / 8) / (1 - δ / 8)) * (1 / (8 * Real.pi) * I) ≤ 1 * (1 / (8 * Real.pi) * I) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    have h6 : ∀ u₁ u₂ u₃ u₄ : ℝ, G * (u₁ + (u₂ + u₃ + u₄)) = G * u₁ + G * u₂ + G * u₃ + G * u₄ := by intros; ring
    rw [h6, h3, h4] at h1
    linarith
  have hT' := mul_le_mul_of_nonneg_left hT (sq_nonneg cs)
  have h6 : cs ^ 2 * (E + 2 * L + M * lm - M * la - (M * (2 * Real.pi * Λ + Real.pi) + m₀ * A) / a) =
      cs ^ 2 * E + 2 * (cs ^ 2 * L) + cs ^ 2 * (M * lm) - cs ^ 2 * (M * la) -
      (cs ^ 2 * (2 * Real.pi * M / a) * Λ + cs ^ 2 * (M * Real.pi / a) + cs ^ 2 * m₀ / a * A) := by ring
  rw [h6] at hT'
  have h7 : cs ^ 2 * (2 * Real.pi * M / a) * Λ ≤ cs ^ 2 * (δ * m₀ / 2) * Λ := by gcongr
  have h8 : cs ^ 2 * m₀ / a * A ≤ Pe * A := by gcongr
  have h9 : G * m₀ * E ≤ cs ^ 2 * E := by gcongr
  have h10 : δ * cs ^ 2 * (m₀ * (Λ - l4)) ≤ δ * cs ^ 2 * L := by gcongr
  linarith

/-- The energy is at least a positive multiple of the logarithm of the smallest scale, up to a constant. -/
theorem filament_core {G cs Pe B₀ : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hPe : 0 < Pe) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ)
    (hbundle : ∀ p q : ℝ, p < q → 0 < bundleMass μ p q →
      G * bundleMass μ p q ^ 2 < (q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ C : ℝ, 0 < κ ∧ ∀ ρ B X Y, IsFilament B₀ μ ρ B X Y →
      ∃ Λ : ℝ, 0 ≤ Λ ∧ κ * Λ - C ≤ filamentEnergy G cs Pe 1 1 B₀ ρ B ∧
        ∀ (x : E2) (s : ℝ), s < Real.exp (-Λ) → ∫ y in Metric.ball x s, ρ y ≤ η * cs ^ 2 / G := by
  obtain ⟨δ, hδ0, hδ, hmargin⟩ := margin hG hcs hμ₀ hμ hbundle
  set M := ∫ s, μ s with hM
  have hM0 : 0 ≤ M := integral_nonneg hμ₀
  set m₀ := η * cs ^ 2 / G with hm₀def
  have hm₀ : 0 < m₀ := by positivity
  have hGm : G * m₀ = η * cs ^ 2 := by rw [hm₀def]; field_simp
  have hm₁ : G * m₀ ≤ cs ^ 2 := by rw [hGm]; nlinarith [sq_nonneg cs]
  have hpi := Real.pi_pos
  set a := 1 + cs ^ 2 * m₀ / Pe + 4 * Real.pi * M / (δ * m₀) with ha
  have ha1 : 1 ≤ a := by
    have h1 : 0 ≤ cs ^ 2 * m₀ / Pe := by positivity
    have h2 : 0 ≤ 4 * Real.pi * M / (δ * m₀) := by positivity
    linarith
  have ha0 : 0 < a := by linarith
  have ha2 : cs ^ 2 * m₀ / a ≤ Pe := by
    rw [div_le_iff₀ ha0]
    have h2 : 0 ≤ 4 * Real.pi * M / (δ * m₀) := by positivity
    have h3 : Pe * (cs ^ 2 * m₀ / Pe) = cs ^ 2 * m₀ := by field_simp
    nlinarith
  have ha3 : 2 * Real.pi * M / a ≤ δ * m₀ / 2 := by
    rw [div_le_iff₀ ha0]
    have h1 : 0 ≤ cs ^ 2 * m₀ / Pe := by positivity
    have h3 : δ * m₀ / 2 * (4 * Real.pi * M / (δ * m₀)) = 2 * Real.pi * M := by field_simp; ring
    have h4 : 0 < δ * m₀ / 2 := by positivity
    nlinarith
  set CQ := (1 - δ) / (8 * Real.pi * G) * ((1 + 1 / (δ / 8)) * B₀ ^ 2 * (Real.pi * M / ((1 - δ / 8) * m₀))) +
        M * (M * (M * Real.log 16) / (δ / 8 * m₀)) with hCQ
  refine ⟨δ * cs ^ 2 * m₀ / 2, δ * cs ^ 2 * m₀ * Real.log 4 - cs ^ 2 * (M * Real.log m₀) + cs ^ 2 * (M * Real.log a) +
    cs ^ 2 * (M * Real.pi / a) + 7 * (G * m₀) * M + G * CQ, by positivity, ?_⟩
  intro ρ B X Y h
  have hMρ : ∫ x, ρ x = M := total_mass hμ h
  have hfin := massMeasure_finite h.nonneg h.integrable
  obtain ⟨sm, s₀, hs⟩ := exists_scale (massMeasure ρ) (massMeasure_ac ρ) hm₀
  have hsm1 : sm ≤ 1 := (hs.sm_le 0).trans (hs.le_one 0)
  refine ⟨Real.log (1 / sm), Real.log_nonneg (by rw [le_div_iff₀ hs.sm_pos]; simpa using hsm1), ?_, ?_⟩
  swap
  · intro x s hx
    rw [Real.log_div one_ne_zero hs.sm_pos.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hs.sm_pos] at hx
    rw [← dm_mass h.nonneg h.integrable]
    exact (dm_mono _ x (hx.le.trans (hs.sm_le x))).trans (hs.mass_le x)
  set Λ := Real.log (1 / sm) with hΛ
  have hT := thermal_bound h.nonneg h.integrable h.thermal h.area hm₀ hs ha1
  have hL := log_scale_lower h.nonneg h.integrable hm₀ hs
  have hW := grav_lower h.nonneg h.integrable h.gravity
  have hsplit := split_scales (massMeasure ρ) hs
  have hsmall := small_scales h.nonneg h.integrable hm₀ hs
  have hlarge := large_scales hG hcs hδ0 hδ hmargin h hm₀ hm₁ hs
  obtain ⟨hpm, hpi'⟩ := integrable_pressure h.nonneg h.integrable h.thermal hm₀ hs
  rw [lintegral_mass h.nonneg h.integrable (fun x => Real.posLog_nonneg) hpm hpi', massMeasure_univ h.nonneg h.integrable] at hsmall
  rw [hMρ] at hT hsmall hlarge
  set E := ∫ x, ρ x * Real.posLog (ρ x * s₀ x ^ 2 / m₀) with hE
  set L := ∫ x, ρ x * Real.log (1 / s₀ x) with hLdef
  set A := volume.real {x | 0 < ρ x} with hA
  set I := ∫ x, ‖B x - B₀ • ey‖ ^ 2 with hI
  have hE0 : 0 ≤ E := integral_nonneg fun x => mul_nonneg (h.nonneg x) Real.posLog_nonneg
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  have hA0 : 0 ≤ A := measureReal_nonneg
  have hL0 : 0 ≤ L := integral_nonneg fun x => mul_nonneg (h.nonneg x) (Real.log_nonneg (by
    rw [le_div_iff₀ (hs.sm_pos.trans_le (hs.sm_le x))]; simpa using hs.le_one x))
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have h1d : 0 < 1 - δ / 8 := by linarith
  have h1d' : 0 < 1 - δ := by linarith
  have h2d : 0 < 2 - δ := by linarith
  have hsmall' : ENNReal.ofReal m₀ * (ENNReal.ofReal E + 7 * ENNReal.ofReal M) = ENNReal.ofReal (m₀ * (E + 7 * M)) := by
    rw [ENNReal.ofReal_mul hm₀.le, ENNReal.ofReal_add hE0 (by positivity), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hsmall'] at hsmall
  have hP := hsplit.trans (add_le_add hsmall hlarge)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hP
  have hP' := hW.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hP)
  set W := ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume) with hWdef
  have hF : filamentEnergy G cs Pe 1 1 B₀ ρ B = cs ^ 2 * (∫ x, ρ x * Real.log (ρ x)) + Pe * A + 1 / (8 * Real.pi) * I + G * W := by
    simp only [filamentEnergy, div_one, magEnergy, hA, hI, hWdef]
  rw [hF]
  set T := ∫ x, ρ x * Real.log (ρ x) with hTdef
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hs.sm_pos]; simpa using hsm1)
  exact sum_bound hG hcs hδ0 hδ hm₁ ha2 ha3 hE0 hI0 hA0 hΛ0 hT hP' hL

end FilA

end MagneticThreshold

end
