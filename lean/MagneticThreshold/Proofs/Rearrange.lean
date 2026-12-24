/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Energy

/-! # Symmetric rearrangement: existence, comparison and potentials -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem volume_superlevel_lt_top {ρ : E3 → ℝ} (hρ : Integrable ρ) {c : ℝ} (hc : 0 < c) : volume {x | c < ρ x} < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (hρ.measure_norm_ge_lt_top hc)
  exact (le_of_lt (show c < ρ x from hx)).trans (le_abs_self _)

/-- The volume of a ball around the origin as a function of a point on its surface. -/
def ballVol (x : E3) : ℝ≥0∞ := volume (Metric.ball (0 : E3) ‖x‖)

theorem ballVol_eq (x : E3) : ballVol x = ENNReal.ofReal (‖x‖ ^ 3) * volume (Metric.ball (0 : E3) 1) := by
  have h := Measure.addHaar_ball (volume : Measure E3) 0 (norm_nonneg x)
  rw [ballVol, h]
  simp

theorem ballVol_lt_iff {x y : E3} : ballVol x < ballVol y ↔ ‖x‖ < ‖y‖ := by
  have h0 : volume (Metric.ball (0 : E3) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have h1 : volume (Metric.ball (0 : E3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ballVol_eq, ballVol_eq, ENNReal.mul_lt_mul_iff_left h0 h1, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
  exact pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)

theorem ballVol_mono {x y : E3} (h : ‖x‖ ≤ ‖y‖) : ballVol x ≤ ballVol y := measure_mono (Metric.ball_subset_ball h)

theorem measurable_ballVol : Measurable ballVol := by
  have h : ballVol = fun x => ENNReal.ofReal (‖x‖ ^ 3) * volume (Metric.ball (0 : E3) 1) := funext ballVol_eq
  rw [h]
  fun_prop

/-- The set of the points whose ball is smaller than `v` has the volume `v`. -/
theorem volume_ballVol_lt {v : ℝ≥0∞} (hv : v ≠ ⊤) : volume {x : E3 | ballVol x < v} = v := by
  have h0 : volume (Metric.ball (0 : E3) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have h1 : volume (Metric.ball (0 : E3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  let r : ℝ := (v / volume (Metric.ball (0 : E3) 1)).toReal ^ (1 / 3 : ℝ)
  have hq : v / volume (Metric.ball (0 : E3) 1) ≠ ⊤ := ENNReal.div_ne_top hv h0
  have hr : 0 ≤ r := by positivity
  have hr3 : r ^ 3 = (v / volume (Metric.ball (0 : E3) 1)).toReal := by
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  have hvr : v = volume (Metric.ball (0 : E3) r) := by
    rw [Measure.addHaar_ball (volume : Measure E3) 0 hr]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [hr3, ENNReal.ofReal_toReal hq, ENNReal.div_mul_cancel h0 h1]
  have hset : {x : E3 | ballVol x < v} = Metric.ball (0 : E3) r := by
    ext x
    have h2 : ballVol (r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = v := by
      have h3 : ‖r • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)‖ = r := by simp [norm_smul, abs_of_nonneg hr]
      rw [ballVol, hvr, h3]
    have h3 : ‖r • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)‖ = r := by simp [norm_smul, abs_of_nonneg hr]
    rw [mem_setOf_eq, ← h2, ballVol_lt_iff, h3]
    simp
  rw [hset, ← hvr]

/-- Every nonnegative integrable function has a rearrangement around the origin. -/
theorem exists_rearrangement {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) : ∃ σ, IsRearrangement ρ σ := by
  classical
  let F : ℝ → ℝ≥0∞ := fun t => volume {x | t < ρ x}
  have hFanti : Antitone F := fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  let T : E3 → Set ℝ := fun x => {t | 0 ≤ t ∧ ballVol x < F t}
  have hTb : ∀ x : E3, x ≠ 0 → BddAbove (T x) := by
    intro x hx
    have hpos : 0 < ballVol x := Metric.measure_ball_pos volume _ (norm_pos_iff.2 hx)
    have hlim : Tendsto (fun n : ℕ => F n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => volume {x | (n : ℝ) < ρ x}) atTop (𝓝 (volume (⋂ n : ℕ, {x | (n : ℝ) < ρ x}))) := by
        refine tendsto_measure_iInter_atTop (fun n => (nullMeasurableSet_lt aemeasurable_const hρ.aemeasurable))
          (fun n m hnm x hx => (show (n : ℝ) ≤ m by exact_mod_cast hnm).trans_lt (show (m : ℝ) < ρ x from hx)) ⟨1, ?_⟩
        exact (volume_superlevel_lt_top hρ (by norm_num)).ne
      have h2 : (⋂ n : ℕ, {x | (n : ℝ) < ρ x}) = ∅ := by
        ext y
        simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
        exact exists_nat_ge (ρ y)
      rwa [h2, measure_empty] at h1
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
    refine ⟨n, fun t ht => ?_⟩
    by_contra hcon
    push Not at hcon
    exact absurd (ht.2.trans_le (hFanti hcon.le)) (not_lt.2 hn.le)
  let σ : E3 → ℝ := fun x => if x = 0 then 0 else sSup (T x)
  have hσ₀ : ∀ x, 0 ≤ σ x := by
    intro x
    simp only [σ]
    split_ifs
    · exact le_rfl
    · exact Real.sSup_nonneg fun t ht => ht.1
  have hiff : ∀ c : ℝ, 0 ≤ c → ∀ x : E3, x ≠ 0 → (c < σ x ↔ ballVol x < F c) := by
    intro c hc x hx
    simp only [σ, if_neg hx]
    constructor
    · intro h
      have hne : (T x).Nonempty := by
        by_contra hcon
        rw [not_nonempty_iff_eq_empty] at hcon
        rw [hcon, Real.sSup_empty] at h
        exact absurd h (not_lt.2 hc)
      obtain ⟨t, ht, hct⟩ := exists_lt_of_lt_csSup hne h
      exact ht.2.trans_le (hFanti hct.le)
    · intro h
      have hsup : F c = ⨆ n : ℕ, F (c + 1 / ((n : ℝ) + 1)) := by
        have h1 : {x | c < ρ x} = ⋃ n : ℕ, {x | c + 1 / ((n : ℝ) + 1) < ρ x} := by
          ext y
          simp only [mem_setOf_eq, mem_iUnion]
          constructor
          · intro hy
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
            exact ⟨n, by linarith⟩
          · rintro ⟨n, hn⟩
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        have hmono : Monotone fun n : ℕ => {x | c + 1 / ((n : ℝ) + 1) < ρ x} := by
          intro n m hnm y hy
          have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
            have : (n : ℝ) ≤ m := by exact_mod_cast hnm
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          simp only [mem_setOf_eq] at hy ⊢
          linarith
        change volume {x | c < ρ x} = _
        rw [h1, hmono.measure_iUnion]
      rw [hsup] at h
      obtain ⟨n, hn⟩ := lt_iSup_iff.1 h
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact (lt_add_of_pos_right c hpos).trans_le (le_csSup (hTb x hx) ⟨by linarith, hn⟩)
  have hset : ∀ c : ℝ, 0 ≤ c → {x | c < σ x} = {x | ballVol x < F c} \ {0} := by
    intro c hc
    ext x
    by_cases hx : x = 0
    · simp [hx, σ, hc]
    · simp only [mem_setOf_eq, mem_diff, mem_singleton_iff, hx, not_false_eq_true, and_true]
      exact hiff c hc x hx
  refine ⟨σ, ?_, hσ₀, ?_, ?_⟩
  · refine measurable_of_Ioi fun c => ?_
    by_cases hc : 0 ≤ c
    · change MeasurableSet {x | c < σ x}
      rw [hset c hc]
      exact (measurable_ballVol measurableSet_Iio).diff (measurableSet_singleton 0)
    · have : σ ⁻¹' Ioi c = univ := eq_univ_of_forall fun x => (not_le.1 hc).trans_le (hσ₀ x)
      rw [this]
      exact MeasurableSet.univ
  · intro x y hx hxy
    have hx0 : x ≠ 0 := norm_pos_iff.1 hx
    have hy0 : y ≠ 0 := norm_pos_iff.1 (hx.trans_le hxy)
    by_contra hcon
    push Not at hcon
    exact lt_irrefl _ ((hiff _ (hσ₀ x) x hx0).2 ((ballVol_mono hxy).trans_lt ((hiff _ (hσ₀ x) y hy0).1 hcon)))
  · intro c hc
    rw [hset c hc.le, measure_diff_null (measure_singleton 0)]
    exact volume_ballVol_lt (volume_superlevel_lt_top hρ hc).ne

/-- Rearrangement keeps order, almost everywhere. -/
theorem IsRearrangement.ae_le {ρ₁ ρ₂ τ σ : E3 → ℝ} (hρ₁ : Integrable ρ₁) (hτ : IsRearrangement ρ₁ τ) (hσ : IsRearrangement ρ₂ σ)
    (hle : ∀ x, ρ₁ x ≤ ρ₂ x) : ∀ᵐ x, τ x ≤ σ x := by
  have hnull : ∀ q : ℚ, 0 < (q : ℝ) → volume ({x | (q : ℝ) < τ x} \ {x | (q : ℝ) < σ x}) = 0 := by
    intro q hq
    have hτm : MeasurableSet {x | (q : ℝ) < τ x} := hτ.measurable measurableSet_Ioi
    have hσm : MeasurableSet {x | (q : ℝ) < σ x} := hσ.measurable measurableSet_Ioi
    have hvol : volume {x | (q : ℝ) < τ x} ≤ volume {x | (q : ℝ) < σ x} := by
      rw [hτ.volume_eq q hq, hσ.volume_eq q hq]
      exact measure_mono fun x hx => lt_of_lt_of_le hx (hle x)
    have hfin : volume {x | (q : ℝ) < τ x} ≠ ⊤ := by
      rw [hτ.volume_eq q hq]
      exact (volume_superlevel_lt_top hρ₁ hq).ne
    have hvol0 : volume ({x | (q : ℝ) < σ x} \ {0}) = volume {x | (q : ℝ) < σ x} := measure_diff_null (measure_singleton 0)
    by_cases hsub : {x | (q : ℝ) < σ x} \ {0} ⊆ {x | (q : ℝ) < τ x}
    · refine measure_mono_null (diff_subset_diff_right (diff_subset (t := {0}))) ?_
      rw [measure_diff hsub (hσm.diff (measurableSet_singleton 0)).nullMeasurableSet ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.2 hfin)).ne, hvol0]
      exact tsub_eq_zero_of_le hvol
    · obtain ⟨b, ⟨hbσ, hb0⟩, hbτ⟩ := not_subset.1 hsub
      refine measure_mono_null (t := {0}) (fun a ha => ?_) (measure_singleton 0)
      by_contra ha0
      rw [mem_singleton_iff] at ha0 hb0
      simp only [mem_diff, mem_setOf_eq, not_lt] at ha hbτ hbσ
      rcases le_total ‖a‖ ‖b‖ with hab | hab
      · exact absurd (hσ.decreasing a b (norm_pos_iff.2 ha0) hab) (not_le.2 (lt_of_le_of_lt ha.2 hbσ))
      · exact absurd (hτ.decreasing b a (norm_pos_iff.2 hb0) hab) (not_le.2 (lt_of_le_of_lt hbτ ha.1))
  have hall : ∀ᵐ x, ∀ q : ℚ, 0 < (q : ℝ) → ¬((q : ℝ) < τ x ∧ ¬(q : ℝ) < σ x) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < (q : ℝ)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hnull q hq)] with x hx _
      exact hx
    · exact ae_of_all _ fun x h => absurd h hq
  filter_upwards [hall] with x hx
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hcon
  exact hx q ((hσ.nonneg x).trans_lt hq₁) ⟨hq₂, not_lt.2 hq₁.le⟩

/-- The potential in `[0, ∞]`. -/
def lpot (s : E3 → ℝ) (x : E3) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (s z / ‖x - z‖)

/-- The potential of a density that decreases outwards decreases outwards. -/
theorem lpot_antitone {s : E3 → ℝ} (hsm : Measurable s) (hs₀ : ∀ x, 0 ≤ s x) (hdec : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → s y ≤ s x) {x y : E3} (hxy : ‖x‖ ≤ ‖y‖) :
    lpot s y ≤ lpot s x := by
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  let d : E3 := x - y
  have hd : d ≠ 0 := sub_ne_zero.2 hne
  have hd2 : 0 < ‖d‖ ^ 2 := by positivity
  let p : E3 := (1 / 2 : ℝ) • (x + y)
  let L : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ d)ᗮ.reflection
  let T : E3 → E3 := fun z => p + L (z - p)
  have hL : ∀ w, L w = w - (2 * (⟪d, w⟫ / ‖d‖ ^ 2)) • d := by
    intro w
    simp only [L]
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    module
  have hT : MeasurePreserving T volume volume :=
    (measurePreserving_add_left volume p).comp (L.measurePreserving.comp (measurePreserving_sub_right volume p))
  have hTd : ∀ z w, ‖T z - T w‖ = ‖z - w‖ := by
    intro z w
    have h1 : T z - T w = L (z - w) := by
      simp only [T]
      rw [add_sub_add_left_eq_sub, ← map_sub]
      congr 1
      abel
    rw [h1, L.norm_map]
  have hdx : ⟪d, x - p⟫ = ‖d‖ ^ 2 / 2 := by
    have h1 : x - p = (1 / 2 : ℝ) • d := by
      simp only [p, d]
      module
    rw [h1, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hTx : T x = y := by
    simp only [T]
    rw [hL, hdx]
    have h1 : 2 * (‖d‖ ^ 2 / 2 / ‖d‖ ^ 2) = 1 := by field_simp
    rw [h1]
    simp only [p, d]
    module
  have hinv : ∀ z, T (T z) = z := by
    intro z
    simp only [T, L]
    rw [add_sub_cancel_left, Submodule.reflection_reflection]
    abel
  have hTy : T y = x := by rw [← hTx, hinv]
  have hxT : ∀ z, ‖x - T z‖ = ‖y - z‖ := fun z => by rw [← hTy, hTd]
  have hyT : ∀ z, ‖y - T z‖ = ‖x - z‖ := fun z => by rw [← hTx, hTd]
  -- the side of `x` is the side of the origin
  have hside : ∀ z, ‖x - z‖ ≤ ‖y - z‖ → ‖z‖ ≤ ‖T z‖ := by
    intro z hz
    have e1 : ‖T z‖ ^ 2 = ‖z‖ ^ 2 - 4 * (⟪d, z - p⟫ / ‖d‖ ^ 2) * ⟪d, p⟫ := by
      have h1 : T z = z - (2 * (⟪d, z - p⟫ / ‖d‖ ^ 2)) • d := by
        simp only [T]
        rw [hL]
        abel
      have h2 : ⟪d, z⟫ = ⟪d, z - p⟫ + ⟪d, p⟫ := by rw [← inner_add_right, sub_add_cancel]
      rw [h1, norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm d z, h2, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      ring
    have e2 : ⟪d, p⟫ = (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 := by
      simp only [d, p]
      rw [inner_smul_right, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y]
      ring
    have e3 : ⟪d, z - p⟫ = (‖y - z‖ ^ 2 - ‖x - z‖ ^ 2) / 2 := by
      have h1 : z - p = -(1 / 2 : ℝ) • ((x - z) + (y - z)) := by
        simp only [p]
        module
      have h2 : d = (x - z) - (y - z) := by
        simp only [d]
        abel
      rw [h1, h2, inner_smul_right, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (x - z) (y - z)]
      ring
    have h3 : 0 ≤ ⟪d, z - p⟫ := by
      rw [e3]
      have := pow_le_pow_left₀ (norm_nonneg _) hz 2
      linarith
    have h4 : ⟪d, p⟫ ≤ 0 := by
      rw [e2]
      have := pow_le_pow_left₀ (norm_nonneg _) hxy 2
      linarith
    have h5 : ‖z‖ ^ 2 ≤ ‖T z‖ ^ 2 := by
      rw [e1]
      have : (⟪d, z - p⟫ / ‖d‖ ^ 2) * ⟪d, p⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h5
  have hU : ∀ a b : E3, (∀ z, ‖a - T z‖ = ‖b - z‖) → lpot s a = ∫⁻ z, ENNReal.ofReal (s (T z) / ‖b - z‖) := by
    intro a b hab
    have hm : Measurable fun z => ENNReal.ofReal (s z / ‖a - z‖) := by fun_prop
    rw [lpot, ← hT.lintegral_comp hm]
    exact lintegral_congr fun z => by rw [hab]
  have hsT : Measurable fun z => s (T z) := hsm.comp hT.measurable
  have hmx : Measurable fun z => ENNReal.ofReal (s z / ‖x - z‖) := by fun_prop
  have hmy : Measurable fun z => ENNReal.ofReal (s z / ‖y - z‖) := by fun_prop
  have h2 : lpot s y + lpot s y ≤ lpot s x + lpot s x := by
    calc lpot s y + lpot s y = (∫⁻ z, ENNReal.ofReal (s z / ‖y - z‖)) + ∫⁻ z, ENNReal.ofReal (s (T z) / ‖x - z‖) := by
          rw [← hU y x hyT]
          rfl
      _ = ∫⁻ z, (ENNReal.ofReal (s z / ‖y - z‖) + ENNReal.ofReal (s (T z) / ‖x - z‖)) := (lintegral_add_left hmy _).symm
      _ ≤ ∫⁻ z, (ENNReal.ofReal (s z / ‖x - z‖) + ENNReal.ofReal (s (T z) / ‖y - z‖)) := by
          refine lintegral_mono_ae ?_
          have hx' : ∀ᵐ z : E3, z ≠ x := measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
          have hy' : ∀ᵐ z : E3, z ≠ y := measure_eq_zero_iff_ae_notMem.1 (measure_singleton y)
          have h0' : ∀ᵐ z : E3, z ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)
          have h0T : ∀ᵐ z : E3, T z ≠ 0 := hT.quasiMeasurePreserving.ae h0'
          filter_upwards [hx', hy', h0', h0T] with z hzx hzy hz0 hTz0
          have p1 : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
          have p2 : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzy))
          rw [← ENNReal.ofReal_add (div_nonneg (hs₀ _) p2.le) (div_nonneg (hs₀ _) p1.le), ← ENNReal.ofReal_add (div_nonneg (hs₀ _) p1.le) (div_nonneg (hs₀ _) p2.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have key : 0 ≤ (s z - s (T z)) * (1 / ‖x - z‖ - 1 / ‖y - z‖) := by
            rcases le_total ‖x - z‖ ‖y - z‖ with h | h
            · refine mul_nonneg (sub_nonneg.2 (hdec z (T z) (norm_pos_iff.2 hz0) (hside z h))) (sub_nonneg.2 (one_div_le_one_div_of_le p1 h))
            · have h' : ‖x - T z‖ ≤ ‖y - T z‖ := by rw [hxT, hyT]; exact h
              have h3 := hside (T z) h'
              rw [hinv] at h3
              exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hdec (T z) z (norm_pos_iff.2 hTz0) h3)) (sub_nonpos.2 (one_div_le_one_div_of_le p2 h))
          have e : s z / ‖x - z‖ + s (T z) / ‖y - z‖ - (s z / ‖y - z‖ + s (T z) / ‖x - z‖) = (s z - s (T z)) * (1 / ‖x - z‖ - 1 / ‖y - z‖) := by ring
          linarith
      _ = (∫⁻ z, ENNReal.ofReal (s z / ‖x - z‖)) + ∫⁻ z, ENNReal.ofReal (s (T z) / ‖y - z‖) := lintegral_add_left hmx _
      _ = lpot s x + lpot s x := by
          rw [← hU x y hxT]
          rfl
  rw [← two_mul, ← two_mul] at h2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

/-- The mass of `τ ≤ σ`, moved inwards into the ball in which `σ` has the same mass, gains against every function that decreases outwards. -/
theorem bathtub {τ σ : E3 → ℝ} (hτm : Measurable τ) (hσm : Measurable σ) (hτ₀ : ∀ x, 0 ≤ τ x) (hle : ∀ᵐ x, τ x ≤ σ x) {R : ℝ} (hR : 0 ≤ R)
    (hτfin : ∫⁻ x, ENNReal.ofReal (τ x) ≠ ⊤) (hmass : ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (σ x) = ∫⁻ x, ENNReal.ofReal (τ x))
    {V : E3 → ℝ≥0∞} (hVm : Measurable V) (hV : ∀ x y, ‖x‖ ≤ ‖y‖ → V y ≤ V x) :
    ∫⁻ x, ENNReal.ofReal (τ x) * V x ≤ ∫⁻ x in Metric.closedBall (0 : E3) R, ENNReal.ofReal (σ x) * V x := by
  let S : Set E3 := Metric.closedBall 0 R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  let q : E3 := R • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hq : ‖q‖ = R := by simp [q, norm_smul, abs_of_nonneg hR]
  let c : ℝ≥0∞ := V q
  have hτS : ∫⁻ x in S, ENNReal.ofReal (τ x) ≠ ⊤ := ((setLIntegral_le_lintegral _ _).trans_lt (lt_top_iff_ne_top.2 hτfin)).ne
  have hsplit : ∀ f : E3 → ℝ≥0∞, ∫⁻ x, f x = (∫⁻ x in S, f x) + ∫⁻ x in Sᶜ, f x := fun f => (lintegral_add_compl f hS).symm
  have hσsum : ∀ᵐ x, ENNReal.ofReal (σ x) = ENNReal.ofReal (τ x) + ENNReal.ofReal (σ x - τ x) := by
    filter_upwards [hle] with x hx
    rw [← ENNReal.ofReal_add (hτ₀ x) (sub_nonneg.2 hx)]
    congr 1
    ring
  have hout : ∫⁻ x in Sᶜ, ENNReal.ofReal (τ x) = ∫⁻ x in S, ENNReal.ofReal (σ x - τ x) := by
    have h1 : (∫⁻ x in S, ENNReal.ofReal (τ x)) + ∫⁻ x in Sᶜ, ENNReal.ofReal (τ x) =
        (∫⁻ x in S, ENNReal.ofReal (τ x)) + ∫⁻ x in S, ENNReal.ofReal (σ x - τ x) := by
      rw [← hsplit, ← hmass, ← lintegral_add_left (by fun_prop)]
      exact lintegral_congr_ae (ae_restrict_of_ae hσsum)
    exact (ENNReal.add_right_inj hτS).1 h1
  calc ∫⁻ x, ENNReal.ofReal (τ x) * V x
      = (∫⁻ x in S, ENNReal.ofReal (τ x) * V x) + ∫⁻ x in Sᶜ, ENNReal.ofReal (τ x) * V x := hsplit _
    _ ≤ (∫⁻ x in S, ENNReal.ofReal (τ x) * V x) + ∫⁻ x in Sᶜ, ENNReal.ofReal (τ x) * c := by
        refine add_le_add le_rfl (setLIntegral_mono (by fun_prop) fun x hx => ?_)
        refine mul_le_mul_right (hV _ _ ?_) _
        rw [hq]
        simp only [S, mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx.le
    _ = (∫⁻ x in S, ENNReal.ofReal (τ x) * V x) + ∫⁻ x in S, ENNReal.ofReal (σ x - τ x) * c := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_mul_const _ (by fun_prop), hout]
    _ ≤ (∫⁻ x in S, ENNReal.ofReal (τ x) * V x) + ∫⁻ x in S, ENNReal.ofReal (σ x - τ x) * V x := by
        refine add_le_add le_rfl (setLIntegral_mono (by fun_prop) fun x hx => ?_)
        refine mul_le_mul_right (hV _ _ ?_) _
        rw [hq]
        simpa [S] using hx
    _ = ∫⁻ x in S, ENNReal.ofReal (σ x) * V x := by
        rw [← lintegral_add_left (by fun_prop)]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hσsum] with x hx
        rw [hx, add_mul]

theorem IsDensity.of_le {f g : E3 → ℝ} (hg : IsDensity g) (hf : AEStronglyMeasurable f volume) (hf₀ : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) : IsDensity f := by
  have h : ∀ᵐ x, ‖f x‖ ≤ ‖g x‖ := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf₀ x), abs_of_nonneg (hg.nonneg x)]
    exact hle x
  exact ⟨hf₀, hg.integrable.mono hf h, hg.memLp.mono hf h⟩

/-- The rearranged gas has the same integral of every power. -/
theorem IsRearrangement.lintegral_rpow {ρ σ : E3 → ℝ} (hρ : IsDensity ρ) (hσ : IsRearrangement ρ σ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (σ x ^ p) = ∫⁻ x, ENNReal.ofReal (ρ x ^ p) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul volume (ae_of_all _ hσ.nonneg) hσ.measurable.aemeasurable hp,
    lintegral_rpow_eq_lintegral_meas_lt_mul volume (ae_of_all _ hρ.nonneg) hρ.integrable.aestronglyMeasurable.aemeasurable hp]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun c hc => ?_
  rw [hσ.volume_eq c hc]

theorem IsRearrangement.lintegral_eq {ρ σ : E3 → ℝ} (hρ : IsDensity ρ) (hσ : IsRearrangement ρ σ) :
    ∫⁻ x, ENNReal.ofReal (σ x) = ∫⁻ x, ENNReal.ofReal (ρ x) := by
  simpa using hσ.lintegral_rpow hρ one_pos

/-- The rearranged gas is again a density of the paper. -/
theorem IsRearrangement.isDensity {ρ σ : E3 → ℝ} (hρ : IsDensity ρ) (hσ : IsRearrangement ρ σ) : IsDensity σ := by
  have hint : Integrable σ := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hσ.measurable.aestronglyMeasurable (ae_of_all _ hσ.nonneg), hσ.lintegral_eq hρ,
      lintegral_ofReal_ne_top_iff_integrable hρ.integrable.aestronglyMeasurable (ae_of_all _ hρ.nonneg)]
    exact hρ.integrable
  refine ⟨hσ.nonneg, hint, ?_⟩
  have h65 : (6 / 5 : ℝ≥0∞) ≠ 0 := by simp
  have h65' : (6 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hpow : (6 / 5 : ℝ≥0∞).toReal = 6 / 5 := by simp
  have h1 : Integrable fun x => ρ x ^ (6 / 5 : ℝ) := by
    have h2 := (integrable_norm_rpow_iff hρ.memLp.aestronglyMeasurable h65 h65').2 hρ.memLp
    rw [hpow] at h2
    refine h2.congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg x)]
  have h3 : Integrable fun x => σ x ^ (6 / 5 : ℝ) := by
    have hm : AEStronglyMeasurable (fun x => σ x ^ (6 / 5 : ℝ)) volume := (hσ.measurable.pow_const _).aestronglyMeasurable
    rw [← lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ fun x => Real.rpow_nonneg (hσ.nonneg x) _), hσ.lintegral_rpow hρ (by norm_num),
      lintegral_ofReal_ne_top_iff_integrable h1.aestronglyMeasurable (ae_of_all _ fun x => Real.rpow_nonneg (hρ.nonneg x) _)]
    exact h1
  rw [← integrable_norm_rpow_iff hσ.measurable.aestronglyMeasurable h65 h65', hpow]
  refine h3.congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (hσ.nonneg x)]

theorem IsRearrangement.integral_eq {ρ σ : E3 → ℝ} (hρ : IsDensity ρ) (hσ : IsRearrangement ρ σ) : ∫ x, σ x = ∫ x, ρ x := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hσ.nonneg) hσ.measurable.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hρ.nonneg) hρ.integrable.aestronglyMeasurable, hσ.lintegral_eq hρ]

theorem mul_lpot {f g : E3 → ℝ} (hf : ∀ x, 0 ≤ f x) (x : E3) :
    ENNReal.ofReal (f x) * lpot g x = ∫⁻ y, ENNReal.ofReal (f x * g y / ‖x - y‖) := by
  rw [lpot, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← ENNReal.ofReal_mul (hf x), mul_div_assoc]

theorem gravEnergy_lpot {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    ENNReal.ofReal |gravEnergy G ρ| = ENNReal.ofReal (G / 2) * ∫⁻ x, ENNReal.ofReal (ρ x) * lpot ρ x := by
  rw [gravEnergy_double hG hρ]
  congr 1
  exact lintegral_congr fun x => (mul_lpot hρ.nonneg x).symm

theorem measurable_lpot {g : E3 → ℝ} (hg : Measurable g) : Measurable (lpot g) := by
  have h : Measurable (Function.uncurry fun (x z : E3) => ENNReal.ofReal (g z / ‖x - z‖)) := by
    unfold Function.uncurry
    fun_prop
  exact h.lintegral_prod_right'

theorem lpot_swap {f g : E3 → ℝ} (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) :
    ∫⁻ x, ENNReal.ofReal (f x) * lpot g x = ∫⁻ x, ENNReal.ofReal (g x) * lpot f x := by
  rw [lintegral_congr fun x => mul_lpot (g := g) hf₀ x, lintegral_congr fun x => mul_lpot (g := f) hg₀ x, lintegral_lintegral_swap]
  · refine lintegral_congr fun y => lintegral_congr fun x => ?_
    rw [mul_comm (f x), norm_sub_rev]
  · unfold Function.uncurry
    fun_prop

end MagneticThreshold

end
