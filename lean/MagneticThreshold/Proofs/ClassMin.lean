/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Polar
public import MagneticThreshold.Proofs.ClassLimit

/-! # A function of the class that lies closest to the origin -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The functions of the class are bounded by one number. -/
theorem InClass.le_bound {f g : E3 → ℝ} {K : ℝ≥0} {r D : ℝ} (hr : 0 ≤ r) (hg : InClass f K r D g) (x : E3) : g x ≤ K * (2 * r + 1) := by
  rcases lt_or_ge r ‖x‖ with hx | hx
  · rw [hg.supp x hx]
    positivity
  · let y : E3 := EuclideanSpace.single 0 (r + 1)
    have hy : ‖y‖ = r + 1 := by simp [y, abs_of_nonneg (by linarith : 0 ≤ r + 1)]
    have h1 := hg.lip.dist_le_mul x y
    rw [hg.supp y (by linarith), Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg x), dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    have := norm_sub_le x y
    linarith

/-- The volume above a level is the limit of the volumes above slightly higher levels. -/
theorem volume_level_le {h : E3 → ℝ} {s : ℝ} {v : ℝ≥0∞} (H : ∀ δ : ℝ, 0 < δ → volume {x | s + δ < h x} ≤ v) : volume {x | s < h x} ≤ v := by
  have h1 : {x | s < h x} = ⋃ j : ℕ, {x | s + 1 / ((j : ℝ) + 1) < h x} := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨j, by linarith⟩
    · rintro ⟨j, hj⟩
      have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun j : ℕ => {x | s + 1 / ((j : ℝ) + 1) < h x} := by
    intro i j hij x hx
    have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    simp only [mem_setOf_eq] at hx ⊢
    linarith
  rw [h1, hmono.measure_iUnion]
  exact iSup_le fun j => H _ (by positivity)

/-- A limit along an ultrafilter of functions of the class: it is uniform, and it is in the class again. -/
theorem exists_class_limit {f : E3 → ℝ} {K : ℝ≥0} {r D : ℝ} (hr : 0 ≤ r) {u : ℕ → E3 → ℝ} (hu : ∀ m, InClass f K r D (u m)) (U : Ultrafilter ℕ) :
    ∃ g, InClass f K r D g ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in (U : Filter ℕ), ∀ x, |u m x - g x| ≤ ε := by
  have hex : ∀ x, ∃ a, Tendsto (fun m => u m x) (U : Filter ℕ) (𝓝 a) := by
    intro x
    have h1 : ((U.map fun m => u m x : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc 0 (K * (2 * r + 1))) := by
      rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
      exact Filter.Eventually.of_forall fun m : ℕ => ⟨(hu m).nonneg x, (hu m).le_bound hr x⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
    exact ⟨a, ha⟩
  choose g hg using hex
  have hlip : LipschitzWith K g := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((hg x).dist (hg y)) (Filter.Eventually.of_forall fun m => (hu m).lip.dist_le_mul x y)
  have h₀ : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto (hg x) (Filter.Eventually.of_forall fun m => (hu m).nonneg x)
  have hsupp : ∀ x, r < ‖x‖ → g x = 0 := fun x hx =>
    tendsto_nhds_unique (hg x) (tendsto_const_nhds.congr fun m => ((hu m).supp x hx).symm)
  have huni : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in (U : Filter ℕ), ∀ x, |u m x - g x| ≤ ε := by
    intro ε hε
    let δ : ℝ := ε / (4 * (K + 1))
    have hK : (0 : ℝ) ≤ K := K.2
    have hδ : 0 < δ := by positivity
    have hKδ : K * δ ≤ ε / 4 := by
      have h1 : (K + 1) * δ = ε / 4 := by
        simp only [δ]
        field_simp
      nlinarith
    obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : E3) r).finite_cover_balls hδ
    have h1 : ∀ᶠ m in (U : Filter ℕ), ∀ y ∈ t, |u m y - g y| < ε / 4 := by
      rw [Filter.eventually_all_finite htf]
      intro y _
      have h2 := (hg y).eventually (Metric.ball_mem_nhds (g y) (by positivity : 0 < ε / 4))
      filter_upwards [h2] with m hm
      rwa [← Real.dist_eq]
    filter_upwards [h1] with m hm x
    rcases lt_or_ge r ‖x‖ with hx | hx
    · rw [(hu m).supp x hx, hsupp x hx, sub_zero, abs_zero]
      exact hε.le
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hx))
      have h3 := (hu m).lip.dist_le_mul x y
      have h4 := hlip.dist_le_mul x y
      rw [Real.dist_eq] at h3 h4
      have h5 : K * dist x y ≤ K * δ := mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hxy).le hK
      have h6 := hm y hy
      rw [abs_le] at h3 h4 ⊢
      rw [abs_lt] at h6
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h6.1, h6.2]
  refine ⟨g, ⟨hlip, h₀, hsupp, fun s hs => ?_, ?_⟩, huni⟩
  · refine le_antisymm (volume_level_le fun δ hδ => ?_) (volume_level_le fun δ hδ => ?_)
    · obtain ⟨m, hm⟩ := (huni δ hδ).exists
      rw [← (hu m).vol s hs]
      refine measure_mono fun x hx => ?_
      have := abs_le.1 (hm x)
      simp only [mem_setOf_eq] at hx ⊢
      linarith [this.1]
    · obtain ⟨m, hm⟩ := (huni δ hδ).exists
      rw [← (hu m).vol (s + δ) (by linarith)]
      refine measure_mono fun x hx => ?_
      have := abs_le.1 (hm x)
      simp only [mem_setOf_eq] at hx ⊢
      linarith [this.2]
  · exact energy_le_of_uniform_limit (U := (U : Filter ℕ)) (fun m => (hu m).lip) (fun m => (hu m).supp) (fun m => (hu m).energy) hlip huni

theorem InClass.integrable_moment {f g : E3 → ℝ} {K : ℝ≥0} {r D : ℝ} (hg : InClass f K r D g) : Integrable fun x => g x * ‖x‖ ^ 2 := by
  have hc := hg.lip.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) r) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [hg.supp x hx, zero_mul]

theorem exists_closest {f : E3 → ℝ} {K : ℝ≥0} {r D : ℝ} (hr : 0 ≤ r) (hf : InClass f K r D f) :
    ∃ g, InClass f K r D g ∧ ∀ g', InClass f K r D g' → ∫ x, g x * ‖x‖ ^ 2 ≤ ∫ x, g' x * ‖x‖ ^ 2 := by
  let S : Set ℝ := {a | ∃ g, InClass f K r D g ∧ a = ∫ x, g x * ‖x‖ ^ 2}
  have hSne : S.Nonempty := ⟨_, f, hf, rfl⟩
  have hSb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro a ⟨g, hg, rfl⟩
    exact integral_nonneg fun x => mul_nonneg (hg.nonneg x) (by positivity)
  have hseq : ∀ m : ℕ, ∃ g, InClass f K r D g ∧ ∫ x, g x * ‖x‖ ^ 2 < sInf S + 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨a, ⟨g, hg, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))
    exact ⟨g, hg, ha⟩
  choose u hu hum using hseq
  obtain ⟨g, hg, huni⟩ := exists_class_limit hr hu (Filter.hyperfilter ℕ)
  refine ⟨g, hg, fun g' hg' => le_trans ?_ (csInf_le hSb ⟨g', hg', rfl⟩)⟩
  let C : ℝ := ∫ x in Metric.closedBall (0 : E3) r, ‖x‖ ^ 2
  have hC : 0 ≤ C := integral_nonneg fun x => by positivity
  have hmom : IntegrableOn (fun x : E3 => ‖x‖ ^ 2) (Metric.closedBall 0 r) :=
    (by fun_prop : Continuous fun x : E3 => ‖x‖ ^ 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  have h1 : ∀ᶠ m : ℕ in (Filter.hyperfilter ℕ : Filter ℕ), 1 / ((m : ℝ) + 1) < ε / 2 :=
    Nat.hyperfilter_le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨m, hm1, hm2⟩ := (h1.and (huni _ hδ)).exists
  have h2 : (∫ x, g x * ‖x‖ ^ 2) - ∫ x, u m x * ‖x‖ ^ 2 ≤ ε / (2 * (C + 1)) * C := by
    rw [← integral_sub hg.integrable_moment (hu m).integrable_moment, ← integral_const_mul]
    have h3 : ∫ x, (g x * ‖x‖ ^ 2 - u m x * ‖x‖ ^ 2) = ∫ x in Metric.closedBall (0 : E3) r, (g x * ‖x‖ ^ 2 - u m x * ‖x‖ ^ 2) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [mem_closedBall_zero_iff, not_le] at hx
      rw [hg.supp x hx, (hu m).supp x hx, zero_mul, sub_zero]
    rw [h3]
    refine integral_mono (hg.integrable_moment.sub (hu m).integrable_moment).integrableOn (hmom.const_mul _) fun x => ?_
    have h4 := (abs_le.1 (hm2 x)).1
    have h5 : 0 ≤ ‖x‖ ^ 2 := by positivity
    beta_reduce
    nlinarith
  have h6 : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h7 := hum m
  linarith

end MagneticThreshold

end
