/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilADefs

/-! # Step 0: the margin -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

private lemma margin_mass_nonneg {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) {p q : ℝ} (hpq : p ≤ q) :
    0 ≤ bundleMass μ p q := by
  unfold bundleMass
  exact intervalIntegral.integral_nonneg_of_forall hpq hμ₀

private lemma margin_mass_le {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) {p q : ℝ} (hpq : p ≤ q) :
    bundleMass μ p q ≤ ∫ s, μ s := by
  unfold bundleMass
  rw [intervalIntegral.integral_of_le hpq]
  exact setIntegral_le_integral hμ (by filter_upwards with x using hμ₀ x)

private lemma margin_mass_eq_sub {μ : ℝ → ℝ} (hμ : Integrable μ) (p q : ℝ) :
    bundleMass μ p q = (∫ s in (0 : ℝ)..q, μ s) - ∫ s in (0 : ℝ)..p, μ s := by
  unfold bundleMass
  exact (intervalIntegral.integral_interval_sub_left hμ.intervalIntegrable hμ.intervalIntegrable).symm

private lemma margin_mass_eq_sub' {μ : ℝ → ℝ} (hμ : Integrable μ) (p q : ℝ) :
    bundleMass μ p q = (∫ s in p..(0 : ℝ), μ s) - ∫ s in q..(0 : ℝ), μ s := by
  unfold bundleMass
  have h : (∫ s in p..q, μ s) + (∫ s in q..(0 : ℝ), μ s) = ∫ s in p..(0 : ℝ), μ s :=
    intervalIntegral.integral_add_adjacent_intervals hμ.intervalIntegrable hμ.intervalIntegrable
  linarith

private lemma margin_mass_continuous {μ : ℝ → ℝ} (hμ : Integrable μ) :
    Continuous fun z : ℝ × ℝ => bundleMass μ z.1 z.2 := by
  have hF : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, μ s :=
    intervalIntegral.continuous_primitive (fun a b => hμ.intervalIntegrable) 0
  have hEq : (fun z : ℝ × ℝ => bundleMass μ z.1 z.2) =
      fun z : ℝ × ℝ => (∫ s in (0 : ℝ)..z.2, μ s) - ∫ s in (0 : ℝ)..z.1, μ s := by
    funext z
    exact margin_mass_eq_sub hμ z.1 z.2
  rw [hEq]
  exact (hF.comp continuous_snd).sub (hF.comp continuous_fst)

private lemma margin_mass_tail {μ : ℝ → ℝ} (hμ : Integrable μ) {e : ℝ} (he : 0 < e) :
    ∃ R : ℝ, ∀ p q : ℝ, p ≤ q → e ≤ bundleMass μ p q → p ≤ R ∧ -R ≤ q := by
  have h1 : Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, μ s) atTop (𝓝 (∫ s in Ioi (0 : ℝ), μ s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hμ.integrableOn tendsto_id
  have h2 : Tendsto (fun t : ℝ => ∫ s in t..(0 : ℝ), μ s) atBot (𝓝 (∫ s in Iic (0 : ℝ), μ s)) :=
    intervalIntegral_tendsto_integral_Iic 0 hμ.integrableOn tendsto_id
  have he2 : 0 < e / 2 := by linarith
  obtain ⟨R1, hR1⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h1 (e / 2) he2)
  obtain ⟨R2, hR2⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h2 (e / 2) he2)
  have k1 : ∀ t : ℝ, R1 ≤ t → |(∫ s in (0 : ℝ)..t, μ s) - ∫ s in Ioi (0 : ℝ), μ s| < e / 2 := by
    intro t ht
    simpa only [Real.dist_eq] using hR1 t ht
  have k2 : ∀ t : ℝ, t ≤ R2 → |(∫ s in t..(0 : ℝ), μ s) - ∫ s in Iic (0 : ℝ), μ s| < e / 2 := by
    intro t ht
    simpa only [Real.dist_eq] using hR2 t ht
  refine ⟨max R1 (-R2), fun p q hpq hm => ⟨?_, ?_⟩⟩
  · by_contra hc
    have hc' : max R1 (-R2) < p := not_le.1 hc
    have hp : R1 ≤ p := le_trans (le_max_left _ _) hc'.le
    have a1 := abs_lt.1 (k1 p hp)
    have a2 := abs_lt.1 (k1 q (hp.trans hpq))
    have h := margin_mass_eq_sub hμ p q
    linarith [a1.1, a2.2]
  · by_contra hc
    have hc' : q < -max R1 (-R2) := not_le.1 hc
    have hmx : -R2 ≤ max R1 (-R2) := le_max_right _ _
    have hq : q ≤ R2 := by linarith
    have a1 := abs_lt.1 (k2 p (hpq.trans hq))
    have a2 := abs_lt.1 (k2 q hq)
    have h := margin_mass_eq_sub' hμ p q
    linarith [a1.2, a2.1]

private lemma margin_compact {μ : ℝ → ℝ} (hμ : Integrable μ) {e : ℝ} (he : 0 < e) (D : ℝ) :
    IsCompact ({z : ℝ × ℝ | z.1 ≤ z.2} ∩
      ({z : ℝ × ℝ | e ≤ bundleMass μ z.1 z.2} ∩ {z : ℝ × ℝ | (z.2 - z.1) ^ 2 ≤ D})) := by
  have c1 : IsClosed {z : ℝ × ℝ | z.1 ≤ z.2} := isClosed_le continuous_fst continuous_snd
  have c2 : IsClosed {z : ℝ × ℝ | e ≤ bundleMass μ z.1 z.2} :=
    isClosed_le continuous_const (margin_mass_continuous hμ)
  have c3 : IsClosed {z : ℝ × ℝ | (z.2 - z.1) ^ 2 ≤ D} :=
    isClosed_le ((continuous_snd.sub continuous_fst).pow 2) continuous_const
  obtain ⟨R, hR⟩ := margin_mass_tail hμ he
  have hbox : IsCompact (Icc (-(R + D + 1)) (R + D + 1) ×ˢ Icc (-(R + D + 1)) (R + D + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset (c1.inter (c2.inter c3)) ?_
  intro z hz
  have h1 : z.1 ≤ z.2 := hz.1
  have h2 : e ≤ bundleMass μ z.1 z.2 := hz.2.1
  have h3 : (z.2 - z.1) ^ 2 ≤ D := hz.2.2
  obtain ⟨h4, h5⟩ := hR z.1 z.2 h1 h2
  have h6 : 0 ≤ D := le_trans (sq_nonneg _) h3
  have h7 : z.2 - z.1 ≤ D + 1 := by
    nlinarith [sq_nonneg (z.2 - z.1 - 1), sq_nonneg (z.2 - z.1)]
  refine Set.mem_prod.2 ⟨Set.mem_Icc.2 ⟨?_, ?_⟩, Set.mem_Icc.2 ⟨?_, ?_⟩⟩ <;> linarith

private lemma margin_ratio {K : Set (ℝ × ℝ)} (hK : IsCompact K) {a b : ℝ × ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hpos : ∀ z ∈ K, 0 < b z) (hlt : ∀ z ∈ K, a z < b z) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ z ∈ K, a z ≤ θ * b z := by
  rcases K.eq_empty_or_nonempty with h | h
  · refine ⟨0, zero_lt_one, fun z hz => ?_⟩
    simp [h] at hz
  · have hc : ContinuousOn (fun z => a z / b z) K :=
      ha.continuousOn.div hb.continuousOn (fun z hz => (hpos z hz).ne')
    obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn h hc
    refine ⟨a w / b w, (div_lt_one (hpos w hw)).2 (hlt w hw), fun z hz => ?_⟩
    have h1 : a z / b z ≤ a w / b w := isMaxOn_iff.1 hmax z hz
    exact (div_le_iff₀ (hpos z hz)).1 h1

theorem margin {G cs : ℝ} (hG : 0 < G) (hcs : 0 < cs) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ)
    (hbundle : ∀ p q : ℝ, p < q → 0 < bundleMass μ p q →
      G * bundleMass μ p q ^ 2 < (q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ p q : ℝ, p ≤ q →
      G * bundleMass μ p q ^ 2 ≤ (1 - δ) * ((q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q) := by
  have hπ : 0 < 4 * Real.pi ^ 2 := by positivity
  have hcs2 : 0 < cs ^ 2 := by positivity
  have he : 0 < cs ^ 2 / G := div_pos hcs2 hG
  have hK := margin_compact hμ he (8 * Real.pi ^ 2 * G * (∫ s, μ s) ^ 2)
  have hm := margin_mass_continuous hμ
  have hnum : Continuous fun z : ℝ × ℝ => G * bundleMass μ z.1 z.2 ^ 2 :=
    continuous_const.mul (hm.pow 2)
  have hden : Continuous fun z : ℝ × ℝ =>
      (z.2 - z.1) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ z.1 z.2 :=
    (((continuous_snd.sub continuous_fst).pow 2).div_const _).add (continuous_const.mul hm)
  have hpos : ∀ z ∈ ({z : ℝ × ℝ | z.1 ≤ z.2} ∩ ({z : ℝ × ℝ | cs ^ 2 / G ≤ bundleMass μ z.1 z.2} ∩
      {z : ℝ × ℝ | (z.2 - z.1) ^ 2 ≤ 8 * Real.pi ^ 2 * G * (∫ s, μ s) ^ 2})),
      0 < (z.2 - z.1) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ z.1 z.2 := by
    intro z hz
    have h2 : cs ^ 2 / G ≤ bundleMass μ z.1 z.2 := hz.2.1
    have h3 : 0 < bundleMass μ z.1 z.2 := lt_of_lt_of_le he h2
    have h4 : 0 ≤ (z.2 - z.1) ^ 2 / (4 * Real.pi ^ 2) := div_nonneg (sq_nonneg _) hπ.le
    have h5 : 0 < 2 * cs ^ 2 * bundleMass μ z.1 z.2 := mul_pos (by linarith) h3
    linarith
  have hlt : ∀ z ∈ ({z : ℝ × ℝ | z.1 ≤ z.2} ∩ ({z : ℝ × ℝ | cs ^ 2 / G ≤ bundleMass μ z.1 z.2} ∩
      {z : ℝ × ℝ | (z.2 - z.1) ^ 2 ≤ 8 * Real.pi ^ 2 * G * (∫ s, μ s) ^ 2})),
      G * bundleMass μ z.1 z.2 ^ 2 <
        (z.2 - z.1) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ z.1 z.2 := by
    intro z hz
    have h1 : z.1 ≤ z.2 := hz.1
    have h2 : cs ^ 2 / G ≤ bundleMass μ z.1 z.2 := hz.2.1
    have h3 : 0 < bundleMass μ z.1 z.2 := lt_of_lt_of_le he h2
    have h4 : z.1 ≠ z.2 := by
      intro h
      have h5 : bundleMass μ z.1 z.2 = 0 := by
        unfold bundleMass
        rw [h]
        exact intervalIntegral.integral_same
      linarith
    exact hbundle z.1 z.2 (lt_of_le_of_ne h1 h4) h3
  obtain ⟨θ, hθ, hθK⟩ := margin_ratio hK hnum hden hpos hlt
  have hδ2 : min (1 / 2) (1 - θ) ≤ 1 / 2 := min_le_left _ _
  have hδθ : min (1 / 2) (1 - θ) ≤ 1 - θ := min_le_right _ _
  refine ⟨min (1 / 2) (1 - θ), lt_min (by norm_num) (by linarith), hδ2, ?_⟩
  intro p q hpq
  have m0 : 0 ≤ bundleMass μ p q := margin_mass_nonneg hμ₀ hpq
  have mM : bundleMass μ p q ≤ ∫ s, μ s := margin_mass_le hμ₀ hμ hpq
  have hX : 0 ≤ (q - p) ^ 2 / (4 * Real.pi ^ 2) := div_nonneg (sq_nonneg _) hπ.le
  have hY : 0 ≤ cs ^ 2 * bundleMass μ p q := mul_nonneg hcs2.le m0
  have hg : 0 ≤ (q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q := by linarith
  have hhalf : 1 / 2 * ((q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q) ≤
      (1 - min (1 / 2) (1 - θ)) * ((q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q) :=
    mul_le_mul_of_nonneg_right (by linarith) hg
  rcases le_total (bundleMass μ p q) (cs ^ 2 / G) with ha | ha
  · have h1 : bundleMass μ p q * G ≤ cs ^ 2 := (le_div_iff₀ hG).1 ha
    have h2 : bundleMass μ p q * G * bundleMass μ p q ≤ cs ^ 2 * bundleMass μ p q :=
      mul_le_mul_of_nonneg_right h1 m0
    have h3 : G * bundleMass μ p q ^ 2 = bundleMass μ p q * G * bundleMass μ p q := by ring
    refine le_trans ?_ hhalf
    rw [h3]
    linarith
  · rcases le_total (8 * Real.pi ^ 2 * G * (∫ s, μ s) ^ 2) ((q - p) ^ 2) with hb | hb
    · have h1 : bundleMass μ p q ^ 2 ≤ (∫ s, μ s) ^ 2 := pow_le_pow_left₀ m0 mM 2
      have h2 : G * bundleMass μ p q ^ 2 ≤ G * (∫ s, μ s) ^ 2 := mul_le_mul_of_nonneg_left h1 hG.le
      have h3 : 2 * (G * (∫ s, μ s) ^ 2) ≤ (q - p) ^ 2 / (4 * Real.pi ^ 2) := by
        rw [le_div_iff₀ hπ]
        calc 2 * (G * (∫ s, μ s) ^ 2) * (4 * Real.pi ^ 2)
            = 8 * Real.pi ^ 2 * G * (∫ s, μ s) ^ 2 := by ring
          _ ≤ (q - p) ^ 2 := hb
      refine le_trans ?_ hhalf
      linarith
    · have h1 : G * bundleMass μ p q ^ 2 ≤
          θ * ((q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q) :=
        hθK (p, q) ⟨hpq, ha, hb⟩
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hg)

end FilA

end MagneticThreshold

end
