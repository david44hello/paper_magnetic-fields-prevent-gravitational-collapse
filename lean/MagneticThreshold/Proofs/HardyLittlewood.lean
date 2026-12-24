/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The inequality of Hardy and Littlewood -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- Superlevel sets of two functions that decrease outwards are nested, so the volume of the intersection is the smaller one of the volumes. -/
theorem volume_inter_superlevel {f g σ τ : E3 → ℝ} (hσ : IsRearrangement f σ) (hτ : IsRearrangement g τ) (s t : ℝ) :
    volume ({x | s < σ x} ∩ {x | t < τ x}) = min (volume {x | s < σ x}) (volume {x | t < τ x}) := by
  let A : Set E3 := {x | s < σ x}
  let B : Set E3 := {x | t < τ x}
  have h0 : ∀ C : Set E3, volume (C \ {0}) = volume C := fun C => measure_diff_null (measure_singleton 0)
  have hnest : A \ {0} ⊆ B ∨ B \ {0} ⊆ A := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ⟨haA, ha0⟩, haB⟩, ⟨b, ⟨hbB, hb0⟩, hbA⟩⟩ := And.intro (not_subset.1 hcon.1) (not_subset.1 hcon.2)
    rcases le_total ‖a‖ ‖b‖ with h | h
    · exact haB (lt_of_lt_of_le hbB (hτ.decreasing a b (norm_pos_iff.2 ha0) h))
    · exact hbA (lt_of_lt_of_le haA (hσ.decreasing b a (norm_pos_iff.2 hb0) h))
  change volume (A ∩ B) = min (volume A) (volume B)
  refine le_antisymm (le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)) ?_
  rcases hnest with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← h0 A]
    exact measure_mono fun x hx => ⟨hx.1, h hx⟩
  · refine (min_le_right _ _).trans ?_
    rw [← h0 B]
    exact measure_mono fun x hx => ⟨h hx, hx.1⟩

/-- The layer cake formula for the integral of a product. -/
theorem lintegral_mul_layercake {f g : E3 → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (f x * g x) = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), volume ({x | s < f x} ∩ {x | t < g x}) := by
  have h1 : ∀ x, ENNReal.ofReal (f x * g x) = ∫⁻ s in Ioi (0 : ℝ), {x | s < f x}.indicator (fun x => ENNReal.ofReal (g x)) x := by
    intro x
    have h2 : ∀ s : ℝ, {x | s < f x}.indicator (fun x => ENNReal.ofReal (g x)) x = (Iio (f x)).indicator (fun _ => ENNReal.ofReal (g x)) s := fun s => rfl
    simp only [h2]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, setLIntegral_const, Iio_inter_Ioi, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (hg₀ x), mul_comm]
  have hmeas : MeasurableSet {p : E3 × ℝ | p.2 < f p.1} := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  rw [lintegral_congr h1, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hs : MeasurableSet {x | s < f x} := measurableSet_lt measurable_const hf
    beta_reduce
    rw [lintegral_indicator hs, lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hg₀) hg.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    beta_reduce
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hg), inter_comm]
  · have h3 : Measurable (({p : E3 × ℝ | p.2 < f p.1}).indicator fun p : E3 × ℝ => ENNReal.ofReal (g p.1)) :=
      (ENNReal.measurable_ofReal.comp (hg.comp measurable_fst)).indicator hmeas
    exact h3.aemeasurable

theorem hardy_littlewood {f g σ τ : E3 → ℝ} (hf : AEStronglyMeasurable f volume) (hf₀ : ∀ x, 0 ≤ f x) (hg : AEStronglyMeasurable g volume)
    (hg₀ : ∀ x, 0 ≤ g x) (hσ : IsRearrangement f σ) (hτ : IsRearrangement g τ) :
    ∫⁻ x, ENNReal.ofReal (f x * g x) ≤ ∫⁻ x, ENNReal.ofReal (σ x * τ x) := by
  let f' : E3 → ℝ := fun x => max (hf.mk f x) 0
  let g' : E3 → ℝ := fun x => max (hg.mk g x) 0
  have hf' : Measurable f' := hf.stronglyMeasurable_mk.measurable.max measurable_const
  have hg' : Measurable g' := hg.stronglyMeasurable_mk.measurable.max measurable_const
  have hff : f =ᵐ[volume] f' := by
    filter_upwards [hf.ae_eq_mk] with x hx
    change f x = max (hf.mk f x) 0
    rw [← hx, max_eq_left (hf₀ x)]
  have hgg : g =ᵐ[volume] g' := by
    filter_upwards [hg.ae_eq_mk] with x hx
    change g x = max (hg.mk g x) 0
    rw [← hx, max_eq_left (hg₀ x)]
  have hvf : ∀ s, volume {x | s < f' x} = volume {x | s < f x} := fun s => measure_congr <| by
    filter_upwards [hff] with x hx
    exact propext (by change s < f' x ↔ s < f x; rw [hx])
  have hvg : ∀ s, volume {x | s < g' x} = volume {x | s < g x} := fun s => measure_congr <| by
    filter_upwards [hgg] with x hx
    exact propext (by change s < g' x ↔ s < g x; rw [hx])
  have h1 : ∫⁻ x, ENNReal.ofReal (f x * g x) = ∫⁻ x, ENNReal.ofReal (f' x * g' x) := lintegral_congr_ae <| by
    filter_upwards [hff, hgg] with x hx hx'
    rw [hx, hx']
  rw [h1, lintegral_mul_layercake hf' (fun x => le_max_right _ _) hg' (fun x => le_max_right _ _),
    lintegral_mul_layercake hσ.measurable hσ.nonneg hτ.measurable hτ.nonneg]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  rw [volume_inter_superlevel hσ hτ, hσ.volume_eq s hs, hτ.volume_eq t ht, ← hvf, ← hvg]
  exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

end MagneticThreshold

end
