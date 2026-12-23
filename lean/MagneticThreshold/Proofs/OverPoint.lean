/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Space as plane times line -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

def overPointFin : (Fin 2 → ℝ) × ℝ → (Fin 3 → ℝ) :=
  fun p => ![p.1 0, p.1 1, p.2]

lemma measurable_overPointFin : Measurable overPointFin := by
  refine measurable_pi_lambda fun i => ?_
  fin_cases i
  · exact (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
  · exact (measurable_pi_apply (1 : Fin 2)).comp measurable_fst
  · exact measurable_snd

lemma measurePreserving_overPointFin :
    MeasurePreserving overPointFin volume volume := by
  refine ⟨measurable_overPointFin, ?_⟩
  have hrect : ∀ s : Fin 3 → Set ℝ, (∀ i, MeasurableSet (s i)) →
      (Measure.map overPointFin volume) (Set.univ.pi s) =
        ∏ i : Fin 3, (volume : Measure ℝ) (s i) := by
    intro s hs
    rw [Measure.map_apply measurable_overPointFin (MeasurableSet.univ_pi hs)]
    have hpre : overPointFin ⁻¹' Set.univ.pi s =
        (Set.univ.pi (fun j : Fin 2 => s j.castSucc)) ×ˢ (s 2) := by
      ext ⟨u, z⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod]
      constructor
      · intro h
        refine ⟨fun j => ?_, h 2⟩
        fin_cases j
        · exact h 0
        · exact h 1
      · rintro ⟨hu, hz⟩ i
        fin_cases i
        · exact hu 0
        · exact hu 1
        · exact hz
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod]
    have hpi : (volume : Measure (Fin 2 → ℝ)) (Set.univ.pi (fun j : Fin 2 => s j.castSucc)) =
        ∏ j : Fin 2, (volume : Measure ℝ) (s j.castSucc) :=
      Measure.pi_pi (fun _ : Fin 2 => (volume : Measure ℝ)) (fun j : Fin 2 => s j.castSucc)
    rw [hpi, Fin.prod_univ_two, Fin.prod_univ_three]
    rfl
  first | exact Measure.pi_eq hrect | exact (Measure.pi_eq hrect).symm

def overPointME : (E2 × ℝ) ≃ᵐ E3 where
  toFun p := overPoint p.1 p.2
  invFun x := (!₂[x 0, x 1], x 2)
  left_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  measurable_toFun := by
    have h_of2 : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 2)
    have h_to3 : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 3)
    have h1 : MeasurePreserving (Prod.map (@WithLp.ofLp 2 (Fin 2 → ℝ)) (id : ℝ → ℝ)) volume volume := by
      simpa only [Measure.volume_eq_prod] using h_of2.prod (MeasurePreserving.id volume)
    exact h_to3.measurable.comp (measurable_overPointFin.comp h1.measurable)
  measurable_invFun := by
    have h_of3 : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    have h_to2 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have h2 : Measurable (fun f : Fin 3 → ℝ => ((![f 0, f 1] : Fin 2 → ℝ), f 2)) := by
      refine Measurable.prodMk ?_ (measurable_pi_apply 2)
      refine measurable_pi_lambda fun i => ?_
      fin_cases i
      · exact measurable_pi_apply 0
      · exact measurable_pi_apply 1
    have h3 : MeasurePreserving (Prod.map (@WithLp.toLp 2 (Fin 2 → ℝ)) (id : ℝ → ℝ)) volume volume := by
      simpa only [Measure.volume_eq_prod] using h_to2.prod (MeasurePreserving.id volume)
    exact h3.measurable.comp (h2.comp h_of3.measurable)

lemma measurePreserving_overPoint :
    MeasurePreserving overPointME volume volume := by
  have h_of2 : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have h_to3 : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have h1 : MeasurePreserving (Prod.map (@WithLp.ofLp 2 (Fin 2 → ℝ)) (id : ℝ → ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod] using h_of2.prod (MeasurePreserving.id volume)
  exact h_to3.comp (measurePreserving_overPointFin.comp h1)


end MagneticThreshold

end
