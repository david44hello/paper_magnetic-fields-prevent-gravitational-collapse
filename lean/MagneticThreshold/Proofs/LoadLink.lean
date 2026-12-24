/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Loading

/-! # The two ways to measure the load -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- For a regular field the least possible value of `esssup |h| / √G` is the largest mass per flux of the lines in units of the critical one. -/
theorem prove_bestLoad_eq_loadRatio {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρ : Integrable ρ) : bestLoad G ρ B = loadRatio G ρ Ψ := by
  obtain ⟨h1, h2, h3⟩ := prove_lemma_loading hG hB hΨ hρ₀ hρ
  have hs : 0 < √G := Real.sqrt_pos.2 hG
  have hs0 : ENNReal.ofReal √G ≠ 0 := by simpa using hG
  have hmu : 0 < muCrit G := by
    unfold muCrit
    positivity
  by_cases htop : essSup (massPerFlux ρ Ψ) volume < ⊤
  · obtain ⟨h, hh, hsup, -, -⟩ := h3 htop
    have h4 : (⨅ h : {h : E3 → ℝ // IsLoading G ρ B h}, eLpNorm h.1 ∞ volume) = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume := by
      refine le_antisymm ?_ (le_iInf fun h => h2 h.1 h.2)
      rw [← hsup]
      exact iInf_le (fun h : {h : E3 → ℝ // IsLoading G ρ B h} => eLpNorm h.1 ∞ volume) ⟨h, hh⟩
    unfold bestLoad loadRatio
    rw [h4]
    have h5 : 2 * Real.pi * G = √G * (2 * Real.pi * √G) := by
      have h7 := Real.mul_self_sqrt hG.le
      linear_combination (-2 * Real.pi) * h7
    have h6 : ENNReal.ofReal (muCrit G) = (ENNReal.ofReal (2 * Real.pi * √G))⁻¹ := by
      rw [muCrit, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [h5, ENNReal.ofReal_mul hs.le, h6, div_eq_mul_inv, div_eq_mul_inv, inv_inv]
    calc ENNReal.ofReal √G * ENNReal.ofReal (2 * Real.pi * √G) * essSup (massPerFlux ρ Ψ) volume * (ENNReal.ofReal √G)⁻¹
        = (ENNReal.ofReal √G * (ENNReal.ofReal √G)⁻¹) * (essSup (massPerFlux ρ Ψ) volume * ENNReal.ofReal (2 * Real.pi * √G)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hs0 ENNReal.ofReal_ne_top, one_mul]
  · have h4 : essSup (massPerFlux ρ Ψ) volume = ⊤ := not_lt_top_iff.1 htop
    have h5 : IsEmpty {h : E3 → ℝ // IsLoading G ρ B h} := ⟨fun h => htop (h1.1 ⟨h.1, h.2⟩)⟩
    unfold bestLoad loadRatio
    rw [h4, iInf_of_empty, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]


end MagneticThreshold

end
