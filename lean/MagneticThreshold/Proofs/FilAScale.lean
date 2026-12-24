/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilADefs

/-! # Step 1: the scale of a point -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

private lemma volume_ball_eq_zero_center (x : E2) (r : ℝ) :
    volume (Metric.ball x r) = volume (Metric.ball (0 : E2) r) := by
  have hset : Metric.ball x r = ((-x) + ·) ⁻¹' Metric.ball (0 : E2) r := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, neg_add_eq_sub]
  rw [hset, measure_preimage_add]

private lemma exists_radius_dm_le (ν : Measure E2) [IsFiniteMeasure ν] (hν : ν ≪ volume)
    {m₀ : ℝ} (hm₀ : 0 < m₀) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ ∀ x : E2, dm ν x r₁ ≤ m₀ := by
  by_contra h
  push Not at h
  let S0 : ℕ → Set E2 := fun n => Metric.ball (0 : E2) (1 / ((n : ℝ) + 1))
  have h_inter_zero : (⋂ n : ℕ, S0 n) = {0} := by
    ext y
    simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff, S0]
    constructor
    · intro hy
      rw [← dist_eq_zero]
      by_contra hne
      have hpos : 0 < dist y 0 := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      linarith [hy n]
    · rintro rfl n
      simp only [dist_self]
      positivity
  have h_anti_ball : Antitone S0 := by
    intro m n hmn
    apply Metric.ball_subset_ball
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le (by positivity) hle
  have h_tendsto_vol : Tendsto (fun n : ℕ => volume (S0 n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => volume (S0 n)) atTop (𝓝 (volume (⋂ n, S0 n))) :=
      tendsto_measure_iInter_atTop (fun _ => measurableSet_ball.nullMeasurableSet)
        h_anti_ball ⟨0, measure_ball_lt_top.ne⟩
    rw [h_inter_zero, measure_singleton] at ht
    exact ht
  have hN_ex : ∀ k : ℕ, ∃ n : ℕ, volume (S0 n) < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
    exact (h_tendsto_vol.eventually (Iio_mem_nhds hpos)).exists
  choose N hN using hN_ex
  let r : ℕ → ℝ := fun k => 1 / ((N k : ℝ) + 1)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k => by positivity
  have hr_le : ∀ k : ℕ, r k ≤ 1 := fun k => by
    have h1 : (1 : ℝ) ≤ (N k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (N k)]
    exact (div_le_one (by positivity)).mpr h1
  choose x hx using fun k => h (r k) (hr_pos k) (hr_le k)
  let B : ℕ → Set E2 := fun k => Metric.ball (x k) (r k)
  let U : ℕ → Set E2 := fun n => ⋃ k : ℕ, B (n + k)
  let L : Set E2 := ⋂ n : ℕ, U n
  have hvol_le : ∀ n : ℕ, volume L ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    intro n
    calc volume L ≤ volume (U n) := measure_mono (iInter_subset U n)
      _ ≤ ∑' k : ℕ, volume (B (n + k)) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + k + 1) :=
        ENNReal.tsum_le_tsum fun k => by
          change volume (Metric.ball (x (n + k)) (r (n + k))) ≤ _
          rw [volume_ball_eq_zero_center]
          exact (hN (n + k)).le
      _ = ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (2 : ℝ≥0∞)⁻¹ ^ k := by
        congr 1; ext k
        rw [show n + k + 1 = (n + 1) + k by omega, pow_add]
      _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.tsum_mul_left
      _ = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ = (2 : ℝ≥0∞)⁻¹ ^ n := by
        have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
          rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by simp)]
        rw [hsub, inv_inv, pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hlt : (2 : ℝ≥0∞)⁻¹ < 1 := by
    rw [← ENNReal.inv_two_add_inv_two]
    exact ENNReal.lt_add_right (by simp) (by simp)
  have hvolL : volume L = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hvol_le)
      zero_le
  have hνL : ν L = 0 := hν hvolL
  have hU_anti : Antitone U := by
    intro m n hmn y hy
    simp only [U, mem_iUnion] at hy ⊢
    rcases hy with ⟨k, hk⟩
    refine ⟨(n - m) + k, ?_⟩
    rwa [show m + (n - m + k) = n + k by omega]
  have hU_tendsto : Tendsto (fun n : ℕ => ν (U n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => ν (U n)) atTop (𝓝 (ν (⋂ n, U n))) :=
      tendsto_measure_iInter_atTop
        (fun _ => (MeasurableSet.iUnion fun _ => measurableSet_ball).nullMeasurableSet)
        hU_anti ⟨0, measure_ne_top ν (U 0)⟩
    rwa [show (⋂ n, U n) = L from rfl, hνL] at ht
  have hU_ge : ∀ n : ℕ, ENNReal.ofReal m₀ ≤ ν (U n) := by
    intro n
    have h1 : m₀ < (ν (B n)).toReal := hx n
    have h2 : ENNReal.ofReal m₀ ≤ ν (B n) := by
      calc ENNReal.ofReal m₀ ≤ ENNReal.ofReal (ν (B n)).toReal := ENNReal.ofReal_le_ofReal h1.le
        _ = ν (B n) := ENNReal.ofReal_toReal (measure_ne_top ν _)
    have hBn_sub : B n ⊆ U n := fun y hy => mem_iUnion.mpr ⟨0, by simpa using hy⟩
    exact h2.trans (measure_mono hBn_sub)
  have hm₀_le_zero : ENNReal.ofReal m₀ ≤ 0 := ge_of_tendsto' hU_tendsto hU_ge
  exact not_lt_of_ge hm₀_le_zero (ENNReal.ofReal_pos.mpr hm₀)

private def scaleSet (ν : Measure E2) (m₀ : ℝ) (x : E2) : Set ℝ :=
  {s : ℝ | s ∈ Icc 0 1 ∧ dm ν x s ≤ m₀}

private def scaleFun (ν : Measure E2) (m₀ : ℝ) (x : E2) : ℝ :=
  sSup (scaleSet ν m₀ x)

private lemma zero_mem_scaleSet (ν : Measure E2) {m₀ : ℝ} (hm₀ : 0 < m₀) (x : E2) :
    (0 : ℝ) ∈ scaleSet ν m₀ x := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
  simp [dm, Measure.real, hm₀.le]

private lemma scaleSet_nonempty (ν : Measure E2) {m₀ : ℝ} (hm₀ : 0 < m₀) (x : E2) :
    (scaleSet ν m₀ x).Nonempty :=
  ⟨0, zero_mem_scaleSet ν hm₀ x⟩

private lemma scaleSet_bddAbove (ν : Measure E2) (m₀ : ℝ) (x : E2) :
    BddAbove (scaleSet ν m₀ x) :=
  ⟨1, fun _ hs => hs.1.2⟩

private lemma scaleFun_mass_le (ν : Measure E2) [IsFiniteMeasure ν]
    {m₀ : ℝ} (hm₀ : 0 < m₀) (x : E2) :
    dm ν x (scaleFun ν m₀ x) ≤ m₀ := by
  let s := scaleFun ν m₀ x
  have h_lt : ∀ t < s, ν (Metric.ball x t) ≤ ENNReal.ofReal m₀ := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := exists_lt_of_lt_csSup (scaleSet_nonempty ν hm₀ x) ht
    have hdm : dm ν x t ≤ m₀ :=
      (ENNReal.toReal_mono (measure_ne_top ν _)
        (measure_mono (Metric.ball_subset_ball htu.le))).trans hu.2
    calc ν (Metric.ball x t) = ENNReal.ofReal (ν (Metric.ball x t)).toReal :=
        (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      _ ≤ ENNReal.ofReal m₀ := ENNReal.ofReal_le_ofReal hdm
  let A : ℕ → Set E2 := fun n => Metric.ball x (s - 1 / ((n : ℝ) + 1))
  have hA_mono : Monotone A := by
    intro m n hmn
    apply Metric.ball_subset_ball
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith
  have hA_union : (⋃ n : ℕ, A n) = Metric.ball x s := by
    ext y
    simp only [mem_iUnion, Metric.mem_ball, A]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨n, by linarith⟩
  have hA_tendsto : Tendsto (fun n : ℕ => ν (A n)) atTop (𝓝 (ν (Metric.ball x s))) := by
    have ht : Tendsto (fun n : ℕ => ν (A n)) atTop (𝓝 (ν (⋃ n, A n))) :=
      tendsto_measure_iUnion_atTop hA_mono
    rwa [hA_union] at ht
  have hA_le : ∀ n : ℕ, ν (A n) ≤ ENNReal.ofReal m₀ := fun n =>
    h_lt (s - 1 / ((n : ℝ) + 1)) (sub_lt_self s (by positivity))
  have h_le : ν (Metric.ball x s) ≤ ENNReal.ofReal m₀ := le_of_tendsto' hA_tendsto hA_le
  calc dm ν x s = (ν (Metric.ball x s)).toReal := rfl
    _ ≤ (ENNReal.ofReal m₀).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
    _ = m₀ := ENNReal.toReal_ofReal hm₀.le

private lemma scaleFun_lt_mass (ν : Measure E2) {m₀ : ℝ} (hm₀ : 0 < m₀) (x : E2) (s : ℝ)
    (hxs : scaleFun ν m₀ x < s) (hs1 : s ≤ 1) : m₀ < dm ν x s := by
  have h0 : 0 ≤ scaleFun ν m₀ x :=
    le_csSup (scaleSet_bddAbove ν m₀ x) (zero_mem_scaleSet ν hm₀ x)
  by_contra h
  push Not at h
  have hmem : s ∈ scaleSet ν m₀ x := ⟨⟨by linarith, hs1⟩, h⟩
  have hle : s ≤ scaleFun ν m₀ x := le_csSup (scaleSet_bddAbove ν m₀ x) hmem
  linarith

private lemma scaleFun_mass_eq (ν : Measure E2) [IsFiniteMeasure ν] (hν : ν ≪ volume)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (x : E2) (hx1 : scaleFun ν m₀ x < 1) :
    dm ν x (scaleFun ν m₀ x) = m₀ := by
  apply le_antisymm (scaleFun_mass_le ν hm₀ x)
  let s := scaleFun ν m₀ x
  let c := 1 - s
  have hc : 0 < c := sub_pos.mpr hx1
  let r : ℕ → ℝ := fun n => s + c / ((n : ℝ) + 1)
  let C : ℕ → Set E2 := fun n => Metric.closedBall x (r n)
  have hC_anti : Antitone C := by
    intro m n hmn
    apply Metric.closedBall_subset_closedBall
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : c / ((n : ℝ) + 1) ≤ c / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hc.le (by positivity) hle
    linarith
  have hC_inter : (⋂ n : ℕ, C n) = Metric.closedBall x s := by
    ext y
    simp only [mem_iInter, Metric.mem_closedBall, C, r]
    constructor
    · intro hy
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (c / (dist y x - s))
      have h1 : c / (dist y x - s) < (n : ℝ) + 1 := by linarith
      have h2 : c < ((n : ℝ) + 1) * (dist y x - s) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp h1
      have h3 : c / ((n : ℝ) + 1) < dist y x - s :=
        (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact h2)
      linarith [hy n]
    · intro hy n
      have hpos : (0 : ℝ) ≤ c / ((n : ℝ) + 1) := by positivity
      linarith
  have hC_tendsto : Tendsto (fun n : ℕ => ν (C n)) atTop (𝓝 (ν (Metric.closedBall x s))) := by
    have ht : Tendsto (fun n : ℕ => ν (C n)) atTop (𝓝 (ν (⋂ n, C n))) :=
      tendsto_measure_iInter_atTop (fun _ => measurableSet_closedBall.nullMeasurableSet)
        hC_anti ⟨0, measure_ne_top ν (C 0)⟩
    rwa [hC_inter] at ht
  have hC_ge : ∀ n : ℕ, ENNReal.ofReal m₀ ≤ ν (C n) := by
    intro n
    have hr_gt : s < r n := by
      have : (0 : ℝ) < c / ((n : ℝ) + 1) := by positivity
      linarith
    have hr_le : r n ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : c / ((n : ℝ) + 1) ≤ c := div_le_self hc.le h1
      linarith
    have hdm : m₀ < dm ν x (r n) := scaleFun_lt_mass ν hm₀ x (r n) hr_gt hr_le
    calc ENNReal.ofReal m₀ ≤ ENNReal.ofReal (ν (Metric.ball x (r n))).toReal :=
          ENNReal.ofReal_le_ofReal hdm.le
      _ = ν (Metric.ball x (r n)) := ENNReal.ofReal_toReal (measure_ne_top ν _)
      _ ≤ ν (C n) := measure_mono Metric.ball_subset_closedBall
  have h_closed : ENNReal.ofReal m₀ ≤ ν (Metric.closedBall x s) :=
    ge_of_tendsto' hC_tendsto hC_ge
  have hvol_sphere : volume (Metric.sphere x s) = 0 := by rw [Measure.addHaar_sphere]
  have hν_sphere : ν (Metric.sphere x s) = 0 := hν hvol_sphere
  have h_ball : ENNReal.ofReal m₀ ≤ ν (Metric.ball x s) := by
    calc ENNReal.ofReal m₀ ≤ ν (Metric.closedBall x s) := h_closed
      _ ≤ ν (Metric.ball x s ∪ Metric.sphere x s) := measure_mono (fun y hy => by
          simp only [Metric.mem_closedBall, mem_union, Metric.mem_ball, Metric.mem_sphere] at hy ⊢
          exact lt_or_eq_of_le hy)
      _ ≤ ν (Metric.ball x s) + ν (Metric.sphere x s) := measure_union_le _ _
      _ = ν (Metric.ball x s) := by rw [hν_sphere, add_zero]
  calc m₀ = (ENNReal.ofReal m₀).toReal := (ENNReal.toReal_ofReal hm₀.le).symm
    _ ≤ (ν (Metric.ball x s)).toReal := ENNReal.toReal_mono (measure_ne_top ν _) h_ball

private lemma scaleFun_lip (ν : Measure E2) [IsFiniteMeasure ν]
    {m₀ : ℝ} (hm₀ : 0 < m₀) :
    LipschitzWith 1 (scaleFun ν m₀) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  have hy0 : 0 ≤ scaleFun ν m₀ y :=
    le_csSup (scaleSet_bddAbove ν m₀ y) (zero_mem_scaleSet ν hm₀ y)
  by_cases ht : scaleFun ν m₀ x - dist x y ≤ 0
  · linarith
  · push Not at ht
    have hx1 : scaleFun ν m₀ x ≤ 1 :=
      csSup_le (scaleSet_nonempty ν hm₀ x) fun _ hs => hs.1.2
    have hdist : 0 ≤ dist x y := dist_nonneg
    have ht1 : scaleFun ν m₀ x - dist x y ≤ 1 := by linarith
    have hsub : Metric.ball y (scaleFun ν m₀ x - dist x y) ⊆ Metric.ball x (scaleFun ν m₀ x) := by
      intro z hz
      simp only [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z y x, dist_comm x y]
    have hdm : dm ν y (scaleFun ν m₀ x - dist x y) ≤ m₀ :=
      (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)).trans
        (scaleFun_mass_le ν hm₀ x)
    have hmem : scaleFun ν m₀ x - dist x y ∈ scaleSet ν m₀ y := ⟨⟨ht.le, ht1⟩, hdm⟩
    have hle : scaleFun ν m₀ x - dist x y ≤ scaleFun ν m₀ y :=
      le_csSup (scaleSet_bddAbove ν m₀ y) hmem
    linarith

theorem exists_scale (ν : Measure E2) [IsFiniteMeasure ν] (hν : ν ≪ volume) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    ∃ (sm : ℝ) (s₀ : E2 → ℝ), IsScale ν m₀ sm s₀ := by
  obtain ⟨r₁, hr₁_pos, hr₁_le, hr₁_mass⟩ := exists_radius_dm_le ν hν hm₀
  let s₀ : E2 → ℝ := scaleFun ν m₀
  have hr₁_le_s₀ : ∀ x : E2, r₁ ≤ s₀ x := fun x =>
    le_csSup (scaleSet_bddAbove ν m₀ x) ⟨⟨hr₁_pos.le, hr₁_le⟩, hr₁_mass x⟩
  have hbdd : BddBelow (range s₀) := ⟨r₁, by rintro _ ⟨x, rfl⟩; exact hr₁_le_s₀ x⟩
  let sm : ℝ := ⨅ x : E2, s₀ x
  have hr₁_le_sm : r₁ ≤ sm := le_ciInf hr₁_le_s₀
  have hsm_pos : 0 < sm := lt_of_lt_of_le hr₁_pos hr₁_le_sm
  refine ⟨sm, s₀, ?_⟩
  refine
    { sm_pos := hsm_pos
      sm_le := fun x => ciInf_le hbdd x
      le_one := fun x => csSup_le (scaleSet_nonempty ν hm₀ x) fun _ hs => hs.1.2
      lip := scaleFun_lip ν hm₀
      mass_le := fun x => scaleFun_mass_le ν hm₀ x
      lt_mass := fun x s hxs hs1 => scaleFun_lt_mass ν hm₀ x s hxs hs1
      mass_eq := fun x hx1 => scaleFun_mass_eq ν hν hm₀ x hx1
      attained := ?_ }
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (show (⨅ x : E2, s₀ x) < 2 * sm by linarith)
  exact ⟨x, hx.le⟩

end FilA

end MagneticThreshold

end
