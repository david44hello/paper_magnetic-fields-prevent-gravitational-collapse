/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.NoGather
public import MagneticThreshold.Proofs.Outer

/-! # Theorem 10 (a): whatever the slip -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem gravEnergy_nonpos {G : ℝ} (hG : 0 < G) (ρ : E3 → ℝ) : gravEnergy G ρ ≤ 0 := by
  unfold gravEnergy
  have h : 0 ≤ ∫ x, ‖gravField G ρ x‖ ^ 2 := integral_nonneg fun x => by positivity
  have h2 : 0 ≤ 1 / (8 * Real.pi * G) := by positivity
  nlinarith [mul_nonneg h2 h]

/-- Theorem 2 with the best load: the infimum over all loading functions need not be attained for this. -/
theorem outer_of_bestLoad {G B₀ M l : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀) (hl : 0 ≤ l) {ρ : E3 → ℝ} {Bext b : E3 → E3}
    (hρ : IsDensity ρ) (hM : ∫ x, ρ x = M) (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hload : bestLoad G ρ (fun x => Bext x + b x) ≤ ENNReal.ofReal l) :
    |gravEnergy G ρ| ≤ l ^ 2 * magEnergy b + outerConst G l B₀ M := by
  have hsG : 0 < √G := Real.sqrt_pos.2 hG
  have key : ∀ l' : ℝ, l < l' → |gravEnergy G ρ| ≤ l' ^ 2 * magEnergy b + outerConst G l' B₀ M := by
    intro l' hl'
    have h1 : bestLoad G ρ (fun x => Bext x + b x) < ENNReal.ofReal l' :=
      hload.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hl.trans_lt hl')).2 hl')
    unfold bestLoad at h1
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hsG).ne') (Or.inl ENNReal.ofReal_ne_top), iInf_lt_iff] at h1
    obtain ⟨⟨h, hh⟩, h2⟩ := h1
    rw [← ENNReal.ofReal_mul (hl.trans hl'.le)] at h2
    have h3 : ∀ᵐ x, |h x| ≤ √G * l' := by
      have h4 := ae_le_eLpNormEssSup (f := h) (μ := volume)
      filter_upwards [h4] with x hx
      rw [eLpNorm_exponent_top hh.bounded.aestronglyMeasurable] at h2
      have h5 : ‖h x‖ₑ ≤ ENNReal.ofReal (l' * √G) := hx.trans h2.le
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hl.trans hl'.le) hsG.le)] at h5
      rw [← Real.norm_eq_abs, mul_comm]
      exact h5
    have h6 := prove_theorem_outer hG (hl.trans hl'.le) hB₀ hmeas hext hb hρ hh h3
    rwa [hM] at h6
  have hcont : Continuous fun l' : ℝ => l' ^ 2 * magEnergy b + outerConst G l' B₀ M := by
    unfold outerConst
    fun_prop
  refine ge_of_tendsto (hcont.continuousWithinAt (s := Ioi l) (x := l)) ?_
  filter_upwards [self_mem_nhdsWithin] with l' hl'
  exact key l' hl'

theorem prove_theorem_slip_a {G E₀ B₀ M Qs lams : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀) (hlam₀ : 0 ≤ lams) (hlam : lams < 1) {I : Set ℝ}
    {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3} (hρ : ∀ t ∈ I, IsDensity (ρ t)) (hM : ∀ t ∈ I, ∫ x, ρ t x = M)
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U Q : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hU : ∀ t ∈ I, 0 ≤ U t) (hQ : ∀ t ∈ I, Q t ≤ Qs)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀ + Q t)
    (hload : ∀ t ∈ I, bestLoad G (ρ t) (fun x => Bext t x + b t x) ≤ ENNReal.ofReal lams) :
    (∀ t ∈ I, K t + U t + (1 - lams ^ 2) * magEnergy (b t) ≤ E₀ + Qs + outerConst G lams B₀ M ∧
      |gravEnergy G (ρ t)| ≤ lams ^ 2 / (1 - lams ^ 2) * (E₀ + Qs + outerConst G lams B₀ M) + outerConst G lams B₀ M ∧
      (∀ A : Set E3, IsCompact A → ∫ x in A, ρ t x ≤ √(2 * newtonCapacity A * |gravEnergy G (ρ t)| / G)) ∧
      ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ t y ≤ √(2 * R * |gravEnergy G (ρ t)| / G)) ∧
    NoGathering I ρ := by
  have hW : ∀ t ∈ I, |gravEnergy G (ρ t)| ≤ lams ^ 2 * magEnergy (b t) + outerConst G lams B₀ M := fun t ht =>
    outer_of_bestLoad hG hB₀ hlam₀ (hρ t ht) (hM t ht) (hmeas t ht) (hext t ht) (hb t ht) (hload t ht)
  have hneg : ∀ t, gravEnergy G (ρ t) = -|gravEnergy G (ρ t)| := fun t => by
    rw [abs_of_nonpos (gravEnergy_nonpos hG (ρ t)), neg_neg]
  have h1 : 0 < 1 - lams ^ 2 := by nlinarith
  have hmain : ∀ t ∈ I, K t + U t + (1 - lams ^ 2) * magEnergy (b t) ≤ E₀ + Qs + outerConst G lams B₀ M := fun t ht => by
    have h2 := hE t ht
    rw [hneg t] at h2
    have h3 := hW t ht
    have h4 := hQ t ht
    linarith
  have hbound : ∀ t ∈ I, |gravEnergy G (ρ t)| ≤
      lams ^ 2 / (1 - lams ^ 2) * (E₀ + Qs + outerConst G lams B₀ M) + outerConst G lams B₀ M := fun t ht => by
    have h2 : (1 - lams ^ 2) * magEnergy (b t) ≤ E₀ + Qs + outerConst G lams B₀ M := by
      linarith [hmain t ht, hK t ht, hU t ht]
    have h3 : lams ^ 2 * magEnergy (b t) ≤ lams ^ 2 / (1 - lams ^ 2) * (E₀ + Qs + outerConst G lams B₀ M) := by
      calc lams ^ 2 * magEnergy (b t) = lams ^ 2 / (1 - lams ^ 2) * ((1 - lams ^ 2) * magEnergy (b t)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith [hW t ht]
  exact ⟨fun t ht => ⟨hmain t ht, hbound t ht, fun A hA => mass_le_capacity hG (hρ t ht) hA,
    fun x R hR => mass_ball_le hG (hρ t ht) x hR⟩, noGathering_of_bound hG hρ hbound⟩

theorem prove_theorem_slip_a_limsup {G E₀ B₀ M Qs T : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀)
    {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3} (hρ : ∀ t ∈ Ico 0 T, IsDensity (ρ t)) (hM : ∀ t ∈ Ico 0 T, ∫ x, ρ t x = M)
    (hmeas : ∀ t ∈ Ico 0 T, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ Ico 0 T, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ Ico 0 T, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ Ico 0 T, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U Q : ℝ → ℝ}
    (hK : ∀ t ∈ Ico 0 T, 0 ≤ K t) (hU : ∀ t ∈ Ico 0 T, 0 ≤ U t) (hQ : ∀ t ∈ Ico 0 T, Q t ≤ Qs) (hT : 0 < T)
    (hE : ∀ t ∈ Ico 0 T, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀ + Q t)
    (hlim : limsup (fun t => bestLoad G (ρ t) (fun x => Bext t x + b t x)) (𝓝[<] T) < 1) :
    ∃ T₀ ∈ Ico 0 T, NoGathering (Ico T₀ T) ρ := by
  obtain ⟨l, hl₁, hl₂⟩ := exists_between hlim
  have hltop : l ≠ ⊤ := (hl₂.trans ENNReal.one_lt_top).ne
  have hl : l = ENNReal.ofReal l.toReal := (ENNReal.ofReal_toReal hltop).symm
  have hl1 : l.toReal < 1 := by
    have h := (ENNReal.toReal_lt_toReal hltop ENNReal.one_ne_top).2 hl₂
    simpa using h
  have hev := eventually_lt_of_limsup_lt hl₁
  obtain ⟨S, hS, hSsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (T - 1) < T by linarith)).1 hev
  have hS' : S < T := hS
  refine ⟨max 0 ((S + T) / 2), ⟨le_max_left _ _, max_lt hT (by linarith)⟩, ?_⟩
  have hsub : ∀ t ∈ Ico (max 0 ((S + T) / 2)) T, t ∈ Ico 0 T := fun t ht => ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  refine (prove_theorem_slip_a (lams := l.toReal) hG hB₀ ENNReal.toReal_nonneg hl1 (fun t ht => hρ t (hsub t ht)) (fun t ht => hM t (hsub t ht))
    (fun t ht => hmeas t (hsub t ht)) (fun t ht => hext t (hsub t ht)) (fun t ht => hb t (hsub t ht)) (fun t ht => hdiv t (hsub t ht))
    (fun t ht => hK t (hsub t ht)) (fun t ht => hU t (hsub t ht)) (fun t ht => hQ t (hsub t ht)) (fun t ht => hE t (hsub t ht)) ?_).2
  intro t ht
  rw [← hl]
  have h2 : (S + T) / 2 ≤ t := (le_max_right _ _).trans ht.1
  exact (hSsub ⟨by linarith, ht.2⟩ : _ < l).le


end MagneticThreshold

end
