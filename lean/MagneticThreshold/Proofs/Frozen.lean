/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.LipTest

/-! # Mass, flux and loads that are carried along -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private def dyadicBox {n : ℕ} (k : ℕ) (c : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, (c i : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ x i ∧ x i < ((c i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k}

private def unitBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, (0 : ℝ) ≤ x i ∧ x i < 1}

private def dyadicCorner {n : ℕ} (k : ℕ) (c : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun i => (c i : ℝ) * (2 : ℝ)⁻¹ ^ k

private def halfVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun _ => (1 / 2 : ℝ)

private def dyadicParent {n : ℕ} (j k : ℕ) (c : Fin n → ℤ) : Fin n → ℤ :=
  fun i => ⌊(c i : ℝ) * (2 : ℝ)⁻¹ ^ (k - j)⌋

private def goodDyadic {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (c : Fin n → ℤ) :
    Prop :=
  dyadicBox k c ⊆ U ∧ ∀ j < k, ¬ dyadicBox j (dyadicParent j k c) ⊆ U

private lemma norm_le_of_coord_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i : Fin n, ‖x i‖ ≤ δ) :
    ‖x‖ ≤ ((n : ℝ) + 1) * δ := by
  have hsq : ‖x‖ ^ 2 ≤ (((n : ℝ) + 1) * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) 2
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ ≤ (((n : ℝ) + 1) * δ) ^ 2 := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          have h2 : (n : ℝ) * δ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * δ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
          linarith [show (((n : ℝ) + 1) * δ) ^ 2 = ((n : ℝ) + 1) ^ 2 * δ ^ 2 by ring]
  by_contra h
  push_neg at h
  have hnn : 0 ≤ ((n : ℝ) + 1) * δ := by positivity
  nlinarith [norm_nonneg x]

private lemma coord_norm_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖x i‖ ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg (x i), norm_nonneg x]

private lemma measurableSet_dyadicBox {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    MeasurableSet (dyadicBox k c) := by
  have hEq : dyadicBox k c =
      ⋂ i : Fin n, (EuclideanSpace.proj i) ⁻¹'
        Set.Ico ((c i : ℝ) * (2 : ℝ)⁻¹ ^ k) (((c i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k) := by
    ext x
    simp [dyadicBox]
  rw [hEq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma mem_dyadicBox_floor {n : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ dyadicBox k (fun i => ⌊x i * (2 : ℝ) ^ k⌋) := by
  intro i
  have hr_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hmul : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  constructor
  · calc (⌊x i * (2 : ℝ) ^ k⌋ : ℝ) * (2 : ℝ)⁻¹ ^ k
        ≤ (x i * (2 : ℝ) ^ k) * (2 : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_right (Int.floor_le _) hr_pos.le
      _ = x i := by rw [mul_assoc, hmul, mul_one]
  · calc x i = (x i * (2 : ℝ) ^ k) * (2 : ℝ)⁻¹ ^ k := by rw [mul_assoc, hmul, mul_one]
      _ < ((⌊x i * (2 : ℝ) ^ k⌋ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k :=
          mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hr_pos

private lemma dyadicBox_eq_of_mem {n : ℕ} {k : ℕ} {c₁ c₂ : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : x ∈ dyadicBox k c₁) (h₂ : x ∈ dyadicBox k c₂) :
    c₁ = c₂ := by
  funext i
  have hr_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have h12 : (c₁ i : ℝ) < (c₂ i : ℝ) + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt (h₁ i).1 (h₂ i).2) hr_pos.le
  have h21 : (c₂ i : ℝ) < (c₁ i : ℝ) + 1 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt (h₂ i).1 (h₁ i).2) hr_pos.le
  have h12' : c₁ i < c₂ i + 1 := by exact_mod_cast h12
  have h21' : c₂ i < c₁ i + 1 := by exact_mod_cast h21
  omega

private lemma dyadicBox_subset_parent {n : ℕ} {j k : ℕ} (hjk : j ≤ k) (c : Fin n → ℤ) :
    dyadicBox k c ⊆ dyadicBox j (dyadicParent j k c) := by
  intro x hx i
  have hpow_inv : (2 : ℝ)⁻¹ ^ (k - j) * (2 : ℝ)⁻¹ ^ j = (2 : ℝ)⁻¹ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  have hpow_mul : (2 : ℝ) ^ (k - j) * (2 : ℝ)⁻¹ ^ (k - j) = 1 := by
    rw [← mul_pow]
    norm_num
  have hpow_eq : (2 : ℝ) ^ (k - j) * (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ j := by
    rw [← hpow_inv, ← mul_assoc, hpow_mul, one_mul]
  have hr_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hj_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ j := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (k - j) := by positivity
  let d : ℤ := ⌊(c i : ℝ) * (2 : ℝ)⁻¹ ^ (k - j)⌋
  have hd_le : (d : ℝ) ≤ (c i : ℝ) * (2 : ℝ)⁻¹ ^ (k - j) := Int.floor_le _
  have hd_lt : (c i : ℝ) * (2 : ℝ)⁻¹ ^ (k - j) < (d : ℝ) + 1 := Int.lt_floor_add_one _
  have hc_lt_real : (c i : ℝ) < ((d : ℝ) + 1) * (2 : ℝ) ^ (k - j) := by
    calc (c i : ℝ) = ((c i : ℝ) * (2 : ℝ)⁻¹ ^ (k - j)) * (2 : ℝ) ^ (k - j) := by
          rw [mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ (k - j)), hpow_mul, mul_one]
      _ < ((d : ℝ) + 1) * (2 : ℝ) ^ (k - j) := mul_lt_mul_of_pos_right hd_lt h2_pos
  have hc_lt_int : c i < (d + 1) * (2 : ℤ) ^ (k - j) := by
    have h1 : ((c i : ℤ) : ℝ) < (((d + 1) * (2 : ℤ) ^ (k - j) : ℤ) : ℝ) := by
      push_cast
      exact hc_lt_real
    exact_mod_cast h1
  have hc_le_int : c i + 1 ≤ (d + 1) * (2 : ℤ) ^ (k - j) := by omega
  have hc_le_real : (c i : ℝ) + 1 ≤ ((d : ℝ) + 1) * (2 : ℝ) ^ (k - j) := by
    have h1 : ((c i + 1 : ℤ) : ℝ) ≤ (((d + 1) * (2 : ℤ) ^ (k - j) : ℤ) : ℝ) := by
      exact_mod_cast hc_le_int
    push_cast at h1
    exact h1
  obtain ⟨hx1, hx2⟩ := hx i
  change (d : ℝ) * (2 : ℝ)⁻¹ ^ j ≤ x i ∧ x i < ((d : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j
  constructor
  · calc (d : ℝ) * (2 : ℝ)⁻¹ ^ j
        ≤ ((c i : ℝ) * (2 : ℝ)⁻¹ ^ (k - j)) * (2 : ℝ)⁻¹ ^ j :=
          mul_le_mul_of_nonneg_right hd_le hj_pos.le
      _ = (c i : ℝ) * (2 : ℝ)⁻¹ ^ k := by rw [mul_assoc, hpow_inv]
      _ ≤ x i := hx1
  · calc x i < ((c i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := hx2
      _ ≤ (((d : ℝ) + 1) * (2 : ℝ) ^ (k - j)) * (2 : ℝ)⁻¹ ^ k :=
          mul_le_mul_of_nonneg_right hc_le_real hr_pos.le
      _ = ((d : ℝ) + 1) * (2 : ℝ)⁻¹ ^ j := by rw [mul_assoc, hpow_eq]

open scoped Pointwise in
private lemma dyadicBox_eq {n : ℕ} (k : ℕ) (c : Fin n → ℤ) :
    dyadicBox k c =
      (fun x => -dyadicCorner k c + x) ⁻¹' (((2 : ℝ)⁻¹ ^ k : ℝ) • unitBox n) := by
  ext x
  have hr_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hmul : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [Set.mem_preimage, Set.mem_smul_set]
  constructor
  · intro hx
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun i =>
      (x i - (c i : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k, ?_, ?_⟩
    · intro i
      obtain ⟨h1, h2⟩ := hx i
      have hi : ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j =>
          (x j - (c j : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k) i =
          (x i - (c i : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k := rfl
      rw [hi]
      constructor
      · exact mul_nonneg (sub_nonneg.mpr h1) (by positivity)
      · calc (x i - (c i : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k
            < (((c i : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k - (c i : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k :=
              mul_lt_mul_of_pos_right (sub_lt_sub_right h2 _) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k := by ring
          _ = 1 := hmul
    · ext i
      have hL : (((2 : ℝ)⁻¹ ^ k : ℝ) •
          ((EuclideanSpace.equiv (Fin n) ℝ).symm fun j =>
            (x j - (c j : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k)) i =
          ((2 : ℝ)⁻¹ ^ k) * ((x i - (c i : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k) :=
        map_smul (EuclideanSpace.proj i) ((2 : ℝ)⁻¹ ^ k : ℝ) _
      have hR : (-dyadicCorner k c + x) i = -((c i : ℝ) * (2 : ℝ)⁻¹ ^ k) + x i := by
        rw [show (-dyadicCorner k c + x) i = EuclideanSpace.proj i (-dyadicCorner k c + x) from rfl,
          map_add, map_neg]
        rfl
      rw [hL, hR]
      calc ((2 : ℝ)⁻¹ ^ k) * ((x i - (c i : ℝ) * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k)
          = (x i - (c i : ℝ) * (2 : ℝ)⁻¹ ^ k) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) := by ring
        _ = -((c i : ℝ) * (2 : ℝ)⁻¹ ^ k) + x i := by rw [hmul]; ring
  · rintro ⟨u, hu, hux⟩ i
    have hi : ((2 : ℝ)⁻¹ ^ k) * u i = -((c i : ℝ) * (2 : ℝ)⁻¹ ^ k) + x i := by
      have h1 := congrArg (EuclideanSpace.proj i) hux
      rw [map_smul, smul_eq_mul, map_add, map_neg] at h1
      exact h1
    obtain ⟨hu1, hu2⟩ := hu i
    constructor <;> nlinarith

private lemma volume_closedBall_quarter_le_unitBox (n : ℕ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) ≤
      volume (unitBox n) := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ⊆
      (fun x => halfVec n + x) ⁻¹' unitBox n := by
    intro x hx i
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hxi : |x i| ≤ 1 / 4 := by
      rw [← Real.norm_eq_abs]
      exact (coord_norm_le_norm x i).trans hx
    have hadd : (halfVec n + x) i = 1 / 2 + x i := by
      rw [show (halfVec n + x) i = EuclideanSpace.proj i (halfVec n + x) from rfl, map_add]
      rfl
    rw [hadd]
    obtain ⟨h1, h2⟩ := abs_le.mp hxi
    constructor <;> linarith
  calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))
      ≤ volume ((fun x => halfVec n + x) ⁻¹' unitBox n) := measure_mono hsub
    _ = volume (unitBox n) := measure_preimage_add volume (halfVec n) (unitBox n)

open scoped Pointwise in
private lemma closedBall_eq_preimage_smul {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) :
    Metric.closedBall y (R * r) =
      (fun x => -y + x) ⁻¹' ((4 * R * r) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4)) := by
  have h4 : 0 < 4 * R * r := by positivity
  ext x
  simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_preimage, Set.mem_smul_set, sub_zero]
  constructor
  · intro hx
    refine ⟨(4 * R * r)⁻¹ • (-y + x), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h4), neg_add_eq_sub]
      calc (4 * R * r)⁻¹ * ‖x - y‖
          ≤ (4 * R * r)⁻¹ * (R * r) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr h4.le)
        _ = 1 / 4 := by field_simp [hR.ne', hr.ne']
    · rw [smul_smul, mul_inv_cancel₀ h4.ne', one_smul]
  · rintro ⟨u, hu, hux⟩
    have heq : x - y = (4 * R * r) • u := by rw [← neg_add_eq_sub, ← hux]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos h4]
    calc 4 * R * r * ‖u‖ ≤ 4 * R * r * (1 / 4) := mul_le_mul_of_nonneg_left hu h4.le
      _ = R * r := by ring

open scoped Pointwise in
private lemma volume_closedBall_le_mul_dyadicBox {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 < R) (k : ℕ) (c : Fin n → ℤ) :
    volume (Metric.closedBall y (R * (2 : ℝ)⁻¹ ^ k)) ≤
      ENNReal.ofReal |4 * R| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) *
        volume (dyadicBox k c) := by
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have h1 : ENNReal.ofReal |(4 * R * (2 : ℝ)⁻¹ ^ k) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| =
      ENNReal.ofReal |4 * R| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) *
        ENNReal.ofReal |((2 : ℝ)⁻¹ ^ k) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))| := by
    rw [mul_pow, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [abs_pow, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [closedBall_eq_preimage_smul y hR hr, dyadicBox_eq k c,
    measure_preimage_add, measure_preimage_add, Measure.addHaar_smul, Measure.addHaar_smul,
    h1, mul_assoc]
  have hvol := volume_closedBall_quarter_le_unitBox n
  gcongr

private lemma lipschitzWith_volume_image_open_le {n : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith K f)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    volume (f '' U) ≤
      ENNReal.ofReal |4 * (((K : ℝ) + 1) * ((n : ℝ) + 1))| ^
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) * volume U := by
  classical
  let R : ℝ := ((K : ℝ) + 1) * ((n : ℝ) + 1)
  have hR : 0 < R := by positivity
  let C : ℝ≥0∞ :=
    ENNReal.ofReal |4 * R| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let Idx := {p : ℕ × (Fin n → ℤ) // goodDyadic U p.1 p.2}
  have hU_eq : U = ⋃ p : Idx, dyadicBox p.1.1 p.1.2 := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by positivity : (0 : ℝ) < (n : ℝ) + 1))
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hex : ∃ k : ℕ, dyadicBox k (fun i => ⌊x i * (2 : ℝ) ^ k⌋) ⊆ U := by
        refine ⟨k, fun y hy => hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hcoord : ∀ i : Fin n, ‖(y - x) i‖ ≤ (2 : ℝ)⁻¹ ^ k := by
          intro i
          have hx' := mem_dyadicBox_floor k x i
          have hy' := hy i
          have hsub_i : (y - x) i = y i - x i := map_sub (EuclideanSpace.proj i) y x
          rw [hsub_i, Real.norm_eq_abs, abs_le]
          constructor <;> linarith
        calc ‖y - x‖ ≤ ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k :=
              norm_le_of_coord_le (by positivity) hcoord
          _ < ((n : ℝ) + 1) * (δ / ((n : ℝ) + 1)) :=
              mul_lt_mul_of_pos_left hk (by positivity)
          _ = δ := mul_div_cancel₀ _ (by positivity)
      let k₀ := Nat.find hex
      let c₀ : Fin n → ℤ := fun i => ⌊x i * (2 : ℝ) ^ k₀⌋
      have hgood : goodDyadic U k₀ c₀ := by
        refine ⟨Nat.find_spec hex, fun j hj hsub => ?_⟩
        have hx0 : x ∈ dyadicBox k₀ c₀ := mem_dyadicBox_floor k₀ x
        have hx1 : x ∈ dyadicBox j (dyadicParent j k₀ c₀) :=
          dyadicBox_subset_parent hj.le c₀ hx0
        have hx2 : x ∈ dyadicBox j (fun i => ⌊x i * (2 : ℝ) ^ j⌋) :=
          mem_dyadicBox_floor j x
        have hc : dyadicParent j k₀ c₀ = fun i => ⌊x i * (2 : ℝ) ^ j⌋ :=
          dyadicBox_eq_of_mem hx1 hx2
        exact Nat.find_min hex hj (by rw [← hc]; exact hsub)
      exact ⟨⟨(k₀, c₀), hgood⟩, mem_dyadicBox_floor k₀ x⟩
    · rintro ⟨p, hp⟩
      exact p.2.1 hp
  have hdisj : Pairwise (Function.onFun Disjoint fun p : Idx => dyadicBox p.1.1 p.1.2) := by
    intro p q hpq
    rw [Function.onFun, Set.disjoint_left]
    intro x hxp hxq
    rcases lt_trichotomy p.1.1 q.1.1 with hlt | heq | hgt
    · have hxq' := dyadicBox_subset_parent hlt.le q.1.2 hxq
      have hc := dyadicBox_eq_of_mem hxp hxq'
      exact q.2.2 p.1.1 hlt (by rw [← hc]; exact p.2.1)
    · have hxq' : x ∈ dyadicBox p.1.1 q.1.2 := by rwa [heq]
      have hc := dyadicBox_eq_of_mem hxp hxq'
      exact hpq (Subtype.ext (Prod.ext heq hc))
    · have hxp' := dyadicBox_subset_parent hgt.le p.1.2 hxp
      have hc := dyadicBox_eq_of_mem hxq hxp'
      exact p.2.2 q.1.1 hgt (by rw [← hc]; exact q.2.1)
  have hmeas : ∀ p : Idx, MeasurableSet (dyadicBox p.1.1 p.1.2) :=
    fun p => measurableSet_dyadicBox p.1.1 p.1.2
  have hbox_le : ∀ p : Idx, volume (f '' dyadicBox p.1.1 p.1.2) ≤ C * volume (dyadicBox p.1.1 p.1.2) := by
    intro p
    have hsub : f '' dyadicBox p.1.1 p.1.2 ⊆
        Metric.closedBall (f (dyadicCorner p.1.1 p.1.2)) (R * (2 : ℝ)⁻¹ ^ p.1.1) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall]
      have hcoord : ∀ i : Fin n, ‖(x - dyadicCorner p.1.1 p.1.2) i‖ ≤ (2 : ℝ)⁻¹ ^ p.1.1 := by
        intro i
        obtain ⟨h1, h2⟩ := hx i
        have hsub_i : (x - dyadicCorner p.1.1 p.1.2) i =
            x i - (p.1.2 i : ℝ) * (2 : ℝ)⁻¹ ^ p.1.1 := by
          rw [show (x - dyadicCorner p.1.1 p.1.2) i =
            EuclideanSpace.proj i (x - dyadicCorner p.1.1 p.1.2) from rfl, map_sub]
          rfl
        rw [hsub_i, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have hdist : dist x (dyadicCorner p.1.1 p.1.2) ≤ ((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ p.1.1 := by
        rw [dist_eq_norm]
        exact norm_le_of_coord_le (by positivity) hcoord
      calc dist (f x) (f (dyadicCorner p.1.1 p.1.2))
          ≤ (K : ℝ) * dist x (dyadicCorner p.1.1 p.1.2) := hf.dist_le_mul _ _
        _ ≤ ((K : ℝ) + 1) * (((n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ p.1.1) := by
            have hK : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
            exact mul_le_mul hK hdist dist_nonneg (by positivity)
        _ = R * (2 : ℝ)⁻¹ ^ p.1.1 := by simp [R, mul_assoc]
    exact (measure_mono hsub).trans (volume_closedBall_le_mul_dyadicBox _ hR p.1.1 p.1.2)
  calc volume (f '' U)
      = volume (f '' ⋃ p : Idx, dyadicBox p.1.1 p.1.2) :=
        congrArg (fun S => volume (f '' S)) hU_eq
    _ = volume (⋃ p : Idx, f '' dyadicBox p.1.1 p.1.2) := by rw [Set.image_iUnion]
    _ ≤ ∑' p : Idx, volume (f '' dyadicBox p.1.1 p.1.2) := measure_iUnion_le _
    _ ≤ ∑' p : Idx, C * volume (dyadicBox p.1.1 p.1.2) := ENNReal.tsum_le_tsum hbox_le
    _ = C * ∑' p : Idx, volume (dyadicBox p.1.1 p.1.2) := ENNReal.tsum_mul_left
    _ = C * volume (⋃ p : Idx, dyadicBox p.1.1 p.1.2) := by rw [measure_iUnion hdisj hmeas]
    _ = C * volume U := congrArg (fun S => C * volume S) hU_eq.symm

private lemma lipschitzWith_volume_image_eq_zero {n : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith K f)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : volume s = 0) :
    volume (f '' s) = 0 := by
  by_contra hne
  have hpos : 0 < volume (f '' s) := pos_iff_ne_zero.mpr hne
  let R : ℝ := ((K : ℝ) + 1) * ((n : ℝ) + 1)
  let C : ℝ≥0∞ :=
    ENNReal.ofReal |4 * R| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let M : ℝ≥0∞ := C + 1
  have hC_ne_top : C ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hM_ne_top : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC_ne_top, ENNReal.one_ne_top⟩
  have hM_ne_zero : M ≠ 0 := by simp [M]
  let δ : ℝ≥0∞ := min 1 (volume (f '' s))
  have hδ_pos : 0 < δ := lt_min zero_lt_one hpos
  have hδ_le : δ ≤ volume (f '' s) := min_le_right _ _
  have hr_pos : 0 < δ / M := ENNReal.div_pos hδ_pos.ne' hM_ne_top
  have htm : volume (toMeasurable volume s) = 0 := by rw [measure_toMeasurable, hs]
  have hlt : volume (toMeasurable volume s) < δ / M := by rwa [htm]
  obtain ⟨U, hsub, hUopen, hUvol⟩ :=
    Measure.OuterRegular.outerRegular (μ := volume) (measurableSet_toMeasurable volume s)
      (δ / M) hlt
  have hsU : s ⊆ U := (subset_toMeasurable volume s).trans hsub
  have hle : volume (f '' s) ≤ M * volume U :=
    calc volume (f '' s)
        ≤ volume (f '' U) := measure_mono (Set.image_mono hsU)
      _ ≤ C * volume U := lipschitzWith_volume_image_open_le hf hUopen
      _ ≤ M * volume U := by gcongr; exact le_self_add
  have hlt' : M * volume U < volume (f '' s) :=
    calc M * volume U
        = volume U * M := mul_comm _ _
      _ < (δ / M) * M := ENNReal.mul_lt_mul_left hM_ne_zero hM_ne_top hUvol
      _ = M * (δ / M) := mul_comm _ _
      _ = δ := by
          rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel hM_ne_zero hM_ne_top, mul_one]
      _ ≤ volume (f '' s) := hδ_le
  exact not_lt_of_ge hle hlt'

/-- Change of variables for a deformation. -/
theorem deformation_integral {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin n) → F) :
    (Integrable f ↔ Integrable fun a => (fderiv ℝ X a).det • f (X a)) ∧ ∫ x, f x = ∫ a, (fderiv ℝ X a).det • f (X a) := by
  obtain ⟨KX, hLipX⟩ := hX.lipschitz
  have hgood : ∀ᵐ a, DifferentiableAt ℝ X a ∧ 0 < (fderiv ℝ X a).det :=
    hLipX.ae_differentiableAt.and hX.det_pos
  let N : Set (EuclideanSpace ℝ (Fin n)) :=
    toMeasurable volume {a | ¬ (DifferentiableAt ℝ X a ∧ 0 < (fderiv ℝ X a).det)}
  let S : Set (EuclideanSpace ℝ (Fin n)) := Nᶜ
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hgood
  have hXS_compl : (X '' S)ᶜ = X '' N := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_image, S]
    constructor
    · intro hx
      refine ⟨Y x, ?_, hX.right_inv x⟩
      by_contra hYN
      exact hx ⟨Y x, hYN, hX.right_inv x⟩
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have heq : b = a := hX.left_inv.injective hba
      exact hb (heq ▸ ha)
  have hS_fderiv : ∀ a ∈ S, HasFDerivWithinAt X (fderiv ℝ X a) S a := by
    intro a ha
    have ha' : DifferentiableAt ℝ X a ∧ 0 < (fderiv ℝ X a).det := by
      by_contra h
      exact ha (subset_toMeasurable _ _ h)
    exact ha'.1.hasFDerivAt.hasFDerivWithinAt
  have hS_inj : Set.InjOn X S := hX.left_inv.injective.injOn
  have hres_S : volume.restrict S = volume := by
    rw [Measure.restrict_congr_set (ae_eq_univ.mpr (by simpa [S] using hN0)),
      Measure.restrict_univ]
  have hres_XS : volume.restrict (X '' S) = volume := by
    rw [Measure.restrict_congr_set (ae_eq_univ.mpr
      (by rw [hXS_compl]; exact lipschitzWith_volume_image_eq_zero hLipX hN0)),
      Measure.restrict_univ]
  have hinteg : IntegrableOn f (X '' S) volume ↔
      IntegrableOn (fun a => |(fderiv ℝ X a).det| • f (X a)) S volume := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul]
    all_goals first | rfl | exact hSm | exact hS_fderiv | exact hS_inj
  have hint : ∫ x in X '' S, f x = ∫ a in S, |(fderiv ℝ X a).det| • f (X a) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul]
    all_goals first | rfl | exact hSm | exact hS_fderiv | exact hS_inj
  rw [IntegrableOn, IntegrableOn, hres_XS, hres_S] at hinteg
  rw [hres_XS, hres_S] at hint
  have habs : (fun a => |(fderiv ℝ X a).det| • f (X a)) =ᵐ[volume]
      (fun a => (fderiv ℝ X a).det • f (X a)) :=
    hX.det_pos.mono fun a ha => by
      dsimp only
      rw [abs_of_pos ha]
  exact ⟨hinteg.trans (integrable_congr habs), hint.trans (integral_congr_ae habs)⟩

/-- A deformation and its inverse map null sets to null sets. -/
theorem deformation_ae {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {p : EuclideanSpace ℝ (Fin n) → Prop} : (∀ᵐ x, p x) ↔ ∀ᵐ a, p (X a) := by
  obtain ⟨KX, hLipX⟩ := hX.lipschitz
  obtain ⟨KY, hLipY⟩ := hX.lipschitz_inv
  rw [ae_iff, ae_iff]
  constructor
  · intro h
    have hset : {a | ¬ p (X a)} = Y '' {x | ¬ p x} := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro ha
        exact ⟨X a, ha, hX.left_inv a⟩
      · rintro ⟨x, hx, rfl⟩
        rwa [hX.right_inv x]
    rw [hset]
    exact lipschitzWith_volume_image_eq_zero hLipY h
  · intro h
    have hset : {x | ¬ p x} = X '' {a | ¬ p (X a)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · intro hx
        exact ⟨Y x, by rwa [hX.right_inv x], hX.right_inv x⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hset]
    exact lipschitzWith_volume_image_eq_zero hLipX h

theorem frozen_mass {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {ρ₀ ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : CarriesDensity X ρ₀ ρ) : ∫ x, ρ x = ∫ a, ρ₀ a := by
  rw [(deformation_integral hX ρ).2]
  refine integral_congr_ae ?_
  filter_upwards [hX.det_pos, hρ] with a hdet hρa
  rw [hρa, smul_eq_mul, mul_div_cancel₀ _ hdet.ne']

private lemma deformation_fderiv_comp_ae {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y) :
    ∀ᵐ a, (fderiv ℝ Y (X a)).comp (fderiv ℝ X a) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧
      (fderiv ℝ Y (X a)).det = ((fderiv ℝ X a).det)⁻¹ := by
  obtain ⟨KX, hLipX⟩ := hX.lipschitz
  obtain ⟨KY, hLipY⟩ := hX.lipschitz_inv
  have hYX_diff : ∀ᵐ a, DifferentiableAt ℝ Y (X a) :=
    (deformation_ae hX).mp hLipY.ae_differentiableAt
  have hYX_eq : Y ∘ X = id := funext hX.left_inv
  filter_upwards [hLipX.ae_differentiableAt, hYX_diff, hX.det_pos] with a hXa hYXa _
  have hcomp : (fderiv ℝ Y (X a)).comp (fderiv ℝ X a) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← fderiv_comp a hYXa hXa, hYX_eq]
    exact (hasFDerivAt_id a).fderiv
  refine ⟨hcomp, ?_⟩
  have hdet_mul : (fderiv ℝ Y (X a)).det * (fderiv ℝ X a).det = 1 := by
    have hlin : (fderiv ℝ Y (X a)).toLinearMap.comp (fderiv ℝ X a).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hcomp
    have hd := congrArg LinearMap.det hlin
    rw [LinearMap.det_comp, LinearMap.det_id] at hd
    exact hd
  exact eq_inv_of_mul_eq_one_left hdet_mul

private lemma isDeformation_symm {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y) :
    IsDeformation Y X where
  lipschitz := hX.lipschitz_inv
  lipschitz_inv := hX.lipschitz
  left_inv := hX.right_inv
  right_inv := hX.left_inv
  det_pos := by
    rw [deformation_ae hX]
    filter_upwards [deformation_fderiv_comp_ae hX, hX.det_pos] with a ⟨_, hdet_inv⟩ hdet
    rw [hdet_inv]
    exact inv_pos.mpr hdet

private lemma carriesDensity_symm {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {ρ₀ ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : CarriesDensity X ρ₀ ρ) :
    CarriesDensity Y ρ ρ₀ := by
  rw [CarriesDensity, deformation_ae hX]
  filter_upwards [deformation_fderiv_comp_ae hX, hX.det_pos, hρ] with a ⟨_, hdet_inv⟩ hdet hρa
  rw [hX.left_inv a, hdet_inv, hρa, div_inv_eq_mul, div_mul_cancel₀ _ hdet.ne']

private lemma carriesField_symm {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {B₀ B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hB : CarriesField X B₀ B) :
    CarriesField Y B B₀ := by
  rw [CarriesField, deformation_ae hX]
  filter_upwards [deformation_fderiv_comp_ae hX, hX.det_pos, hB] with a ⟨hcomp, hdet_inv⟩ hdet hBa
  rw [hX.left_inv a, hdet_inv, inv_inv, hBa, map_smul, smul_smul, mul_inv_cancel₀ hdet.ne',
    one_smul]
  have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L (B₀ a))
    hcomp
  simpa [ContinuousLinearMap.comp_apply] using h1.symm

private lemma norm_fderiv_le_of_lipschitzWith {n : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith K f)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ f a‖ ≤ K := by
  by_cases hda : DifferentiableAt ℝ f a
  · refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v => ?_
    have hline : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have hda' : HasFDerivAt f (fderiv ℝ f a) (a + (0 : ℝ) • v) := by
      simpa using hda.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => f (a + t • v)) (fderiv ℝ f a v) 0 :=
      hda'.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun t : ℝ => ‖t⁻¹ • (f (a + t • v) - f a)‖) (𝓝[>] (0 : ℝ))
        (𝓝 ‖fderiv ℝ f a v‖) := by
      simpa using hcomp.tendsto_slope_zero_right.norm
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have hlip := hf.dist_le_mul (a + t • v) a
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at hlip
    calc t⁻¹ * ‖f (a + t • v) - f a‖
        ≤ t⁻¹ * ((K : ℝ) * (t * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht.le)
      _ = (K : ℝ) * ‖v‖ := by field_simp [ht.ne']
  · rw [fderiv_zero_of_not_differentiableAt hda, norm_zero]
    exact K.coe_nonneg

private lemma aestronglyMeasurable_fderiv_apply {n : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : LipschitzWith K f)
    (v : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun a => fderiv ℝ f a v) volume := by
  let g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun k a => ((k : ℝ) + 1) • (f (a + ((k : ℝ) + 1)⁻¹ • v) - f a)
  have hg_meas : ∀ k, AEStronglyMeasurable (g k) volume := by
    intro k
    have h1 : Continuous (fun a : EuclideanSpace ℝ (Fin n) => a + ((k : ℝ) + 1)⁻¹ • v) :=
      continuous_id.add continuous_const
    have h2 : Continuous (fun a : EuclideanSpace ℝ (Fin n) => f (a + ((k : ℝ) + 1)⁻¹ • v)) :=
      hf.continuous.comp h1
    have h3 : Continuous (fun a : EuclideanSpace ℝ (Fin n) => f (a + ((k : ℝ) + 1)⁻¹ • v) - f a) :=
      h2.sub hf.continuous
    have hc : Continuous (g k) := (continuous_const_smul ((k : ℝ) + 1)).comp h3
    exact hc.aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
  filter_upwards [hf.ae_differentiableAt] with a hda
  have hline : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have hda' : HasFDerivAt f (fderiv ℝ f a) (a + (0 : ℝ) • v) := by
    simpa using hda.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (a + t • v)) (fderiv ℝ f a v) 0 :=
    hda'.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (f (a + t • v) - f a)) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ f a v)) := by
    simpa using hcomp.tendsto_slope_zero_right
  have hseq : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun k => by simp),
      Eventually.of_forall fun k => inv_pos.mpr (by positivity)⟩
  refine (hslope.comp hseq).congr fun k => ?_
  simp [g]

private def stdBasisVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm fun j => if j = i then (1 : ℝ) else 0

private lemma euclideanSpace_eq_sum_stdBasis {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • stdBasisVec i := by
  ext j
  change EuclideanSpace.proj j v =
    EuclideanSpace.proj j (∑ i : Fin n, v i • stdBasisVec i)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  have hcoord : ∀ i : Fin n, EuclideanSpace.proj j (stdBasisVec i) =
      if j = i then (1 : ℝ) else 0 :=
    fun _ => rfl
  have hv : EuclideanSpace.proj j v = v j := rfl
  rw [hv]
  simp [hcoord]

private lemma locallyIntegrable_of_carriesDensity {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {ρ₀ ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ₀ : LocallyIntegrable ρ₀)
    (hρ : CarriesDensity X ρ₀ ρ) :
    LocallyIntegrable ρ := by
  obtain ⟨KY, hLipY⟩ := hX.lipschitz_inv
  intro x
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall x 1
  have hYK : IsCompact (Y '' K) := hK.image hLipY.continuous
  refine ⟨K, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  rw [← integrable_indicator_iff hK.measurableSet, (deformation_integral hX (K.indicator ρ)).1]
  have heq : (fun a => (fderiv ℝ X a).det • K.indicator ρ (X a)) =ᵐ[volume]
      (Y '' K).indicator ρ₀ := by
    filter_upwards [hX.det_pos, hρ] with a hdet hρa
    by_cases ha : X a ∈ K
    · have ha' : a ∈ Y '' K := ⟨X a, ha, hX.left_inv a⟩
      simp [ha, ha', hρa, mul_div_cancel₀ _ hdet.ne']
    · have ha' : a ∉ Y '' K := by
        rintro ⟨y, hy, rfl⟩
        exact ha (by rwa [hX.right_inv])
      simp [ha, ha']
  exact (integrable_congr heq).mpr
    ((integrable_indicator_iff hYK.measurableSet).mpr (hρ₀.integrableOn_isCompact hYK))

private lemma locallyIntegrable_of_carriesField {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {B₀ B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hB₀ : LocallyIntegrable B₀)
    (hB : CarriesField X B₀ B) :
    LocallyIntegrable B := by
  obtain ⟨KX, hLipX⟩ := hX.lipschitz
  obtain ⟨KY, hLipY⟩ := hX.lipschitz_inv
  intro x
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall x 1
  have hYK : IsCompact (Y '' K) := hK.image hLipY.continuous
  refine ⟨K, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  rw [← integrable_indicator_iff hK.measurableSet, (deformation_integral hX (K.indicator B)).1]
  have heq : (fun a => (fderiv ℝ X a).det • K.indicator B (X a)) =ᵐ[volume]
      (Y '' K).indicator (fun a => fderiv ℝ X a (B₀ a)) := by
    filter_upwards [hX.det_pos, hB] with a hdet hBa
    by_cases ha : X a ∈ K
    · have ha' : a ∈ Y '' K := ⟨X a, ha, hX.left_inv a⟩
      simp only [Set.indicator_of_mem ha, Set.indicator_of_mem ha', hBa, smul_smul,
        mul_inv_cancel₀ hdet.ne', one_smul]
    · have ha' : a ∉ Y '' K := by
        rintro ⟨y, hy, rfl⟩
        exact ha (by rwa [hX.right_inv])
      simp [ha, ha']
  rw [integrable_congr heq, integrable_indicator_iff hYK.measurableSet]
  have hB₀K : IntegrableOn B₀ (Y '' K) volume := hB₀.integrableOn_isCompact hYK
  have haesm : AEStronglyMeasurable (fun a => fderiv ℝ X a (B₀ a)) (volume.restrict (Y '' K)) := by
    have hlin : (fun a => fderiv ℝ X a (B₀ a)) =
        ∑ i : Fin n, (fun a => (EuclideanSpace.proj i) (B₀ a)) •
          (fun a => fderiv ℝ X a (stdBasisVec i)) := by
      funext a
      rw [Finset.sum_apply]
      conv_lhs => rw [euclideanSpace_eq_sum_stdBasis (B₀ a)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rfl
    rw [hlin]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hB₀K.aestronglyMeasurable).smul
        (aestronglyMeasurable_fderiv_apply hLipX (stdBasisVec i)).restrict
  refine (hB₀K.norm.const_mul (KX : ℝ)).mono' haesm ?_
  exact Eventually.of_forall fun a =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitzWith hLipX a) (norm_nonneg _))

private lemma aestronglyMeasurable_comp_of_deformation {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {h₀ h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ᵐ a, h (X a) = h₀ a)
    (hm₀ : AEStronglyMeasurable h₀ volume) :
    AEStronglyMeasurable h volume := by
  obtain ⟨KY, hLipY⟩ := hX.lipschitz_inv
  refine ⟨hm₀.mk h₀ ∘ Y, hm₀.stronglyMeasurable_mk.comp_measurable hLipY.continuous.measurable, ?_⟩
  change ∀ᵐ x, h x = (hm₀.mk h₀ ∘ Y) x
  rw [deformation_ae hX]
  filter_upwards [hh, hm₀.ae_eq_mk] with a hha hmk
  simp [hha, hmk, hX.left_inv a]

private lemma eLpNorm_top_eq_top_of_not_aestronglyMeasurable {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ¬ AEStronglyMeasurable f volume) :
    eLpNorm f ∞ volume = ⊤ := by
  by_contra hne
  have hmem : MemLp f ∞ volume := lt_top_iff_ne_top.mpr hne
  exact hf hmem.aestronglyMeasurable

private lemma eLpNorm_top_le_of_deformation {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {h₀ h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ᵐ a, h (X a) = h₀ a)
    (hm : AEStronglyMeasurable h volume) (hm₀ : AEStronglyMeasurable h₀ volume) :
    eLpNorm h ∞ volume ≤ eLpNorm h₀ ∞ volume := by
  have h1 : eLpNorm h ∞ volume = eLpNormEssSup h volume := by
    rw [eLpNorm_exponent_top]
    exact hm
  have h2 : eLpNorm h₀ ∞ volume = eLpNormEssSup h₀ volume := by
    rw [eLpNorm_exponent_top]
    exact hm₀
  rw [h1, h2]
  refine essSup_le_of_ae_le (eLpNormEssSup h₀ volume) ?_
  change ∀ᵐ x, ‖h x‖ₑ ≤ eLpNormEssSup h₀ volume
  rw [deformation_ae hX]
  filter_upwards [hh, ae_le_eLpNormEssSup (f := h₀) (μ := volume)] with a hha hle
  rw [hha]
  exact hle

private lemma eLpNorm_top_eq_of_deformation {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {h₀ h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ᵐ a, h (X a) = h₀ a) :
    eLpNorm h ∞ volume = eLpNorm h₀ ∞ volume := by
  have hh_inv : ∀ᵐ x, h₀ (Y x) = h x :=
    (deformation_ae hX).mpr (hh.mono fun a ha => by rw [hX.left_inv a, ha])
  by_cases hm₀ : AEStronglyMeasurable h₀ volume
  · have hm : AEStronglyMeasurable h volume :=
      aestronglyMeasurable_comp_of_deformation hX hh hm₀
    exact le_antisymm
      (eLpNorm_top_le_of_deformation hX hh hm hm₀)
      (eLpNorm_top_le_of_deformation (isDeformation_symm hX) hh_inv hm₀ hm)
  · have hm : ¬ AEStronglyMeasurable h volume := fun hm =>
      hm₀ (aestronglyMeasurable_comp_of_deformation (isDeformation_symm hX) hh_inv hm)
    rw [eLpNorm_top_eq_top_of_not_aestronglyMeasurable hm,
      eLpNorm_top_eq_top_of_not_aestronglyMeasurable hm₀]

private lemma memLp_top_iff_of_deformation {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : IsDeformation X Y)
    {h₀ h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ᵐ a, h (X a) = h₀ a) :
    MemLp h ∞ volume ↔ MemLp h₀ ∞ volume := by
  change eLpNorm h ∞ volume < ⊤ ↔ eLpNorm h₀ ∞ volume < ⊤
  rw [eLpNorm_top_eq_of_deformation hX hh]

private lemma isTest_lipschitzWith {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsTest φ) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hcont : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hφ.2.exists_bound_of_continuousOn hcont.continuousOn
  let C' : ℝ≥0 := Real.toNNReal (max C 0)
  refine ⟨C', lipschitzWith_of_nnnorm_fderiv_le hdiff fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
  by_cases hx : x ∈ tsupport φ
  · exact (hC x hx).trans (le_max_left C 0)
  · have hfeq : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      by_contra hne
      exact hy (subset_tsupport φ hne)
    rw [hfeq.fderiv_eq]
    simp

private lemma isLoading_of_deformation {G : ℝ} {X Y : E3 → E3} (hX : IsDeformation X Y)
    {ρ₀ ρ : E3 → ℝ} {B₀ B : E3 → E3} {h₀ h : E3 → ℝ}
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀)
    (hρ : CarriesDensity X ρ₀ ρ) (hB : CarriesField X B₀ B)
    (hh : ∀ᵐ a, h (X a) = h₀ a) (hload : IsLoading G ρ₀ B₀ h₀) :
    IsLoading G ρ B h := by
  have hh_mem : MemLp h ∞ volume := (memLp_top_iff_of_deformation hX hh).mpr hload.bounded
  have hh_aesm : AEStronglyMeasurable h volume := hh_mem.aestronglyMeasurable
  have hρ_loc : LocallyIntegrable ρ := locallyIntegrable_of_carriesDensity hX hρ₀ hρ
  have hB_loc : LocallyIntegrable B := locallyIntegrable_of_carriesField hX hB₀ hB
  refine ⟨hh_mem, ?_, ?_, ?_⟩
  · have h_bdd : ∀ᵐ y ∂volume, ‖h y‖ ≤ (eLpNorm h ∞ volume).toReal := by
      have hne : eLpNorm h ∞ volume ≠ ⊤ := ne_of_lt hh_mem
      have htop : eLpNorm h ∞ volume = eLpNormEssSup h volume := by
        rw [eLpNorm_exponent_top]
        exact hh_aesm
      rw [htop] at hne ⊢
      filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with y hy
      have h1 := ENNReal.toReal_mono hne hy
      simpa using h1
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
    have hBK : IntegrableOn B (Metric.closedBall x 1) volume :=
      hB_loc.integrableOn_isCompact (isCompact_closedBall x 1)
    refine (hBK.norm.const_mul (eLpNorm h ∞ volume).toReal).mono'
      (hh_aesm.restrict.smul hBK.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_of_ae h_bdd] with y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  · intro x
    exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
      (hρ_loc.integrableOn_isCompact (isCompact_closedBall x 1)).const_mul _⟩
  · intro φ hφ
    obtain ⟨KX, hLipX⟩ := hX.lipschitz
    obtain ⟨KY, hLipY⟩ := hX.lipschitz_inv
    obtain ⟨Kφ, hLipφ⟩ := isTest_lipschitzWith hφ
    have hφ_diff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
    have hLipφX : ∃ K : ℝ≥0, LipschitzWith K (φ ∘ X) := ⟨Kφ * KX, hLipφ.comp hLipX⟩
    have hSuppφX : HasCompactSupport (φ ∘ X) := by
      refine IsCompact.of_isClosed_subset (hφ.2.image hLipY.continuous) isClosed_closure
        (closure_minimal ?_ (hφ.2.image hLipY.continuous).isClosed)
      intro a ha
      exact ⟨X a, subset_tsupport φ ha, hX.left_inv a⟩
    have hLHS : ∫ x, fderiv ℝ φ x (h x • B x) = ∫ a, fderiv ℝ (φ ∘ X) a (h₀ a • B₀ a) := by
      rw [(deformation_integral hX (fun x => fderiv ℝ φ x (h x • B x))).2]
      refine integral_congr_ae ?_
      filter_upwards [hLipX.ae_differentiableAt, hX.det_pos, hB, hh] with a hXa hdet hBa hha
      have hfcomp : fderiv ℝ (φ ∘ X) a = (fderiv ℝ φ (X a)).comp (fderiv ℝ X a) :=
        fderiv_comp a (hφ_diff (X a)) hXa
      rw [hha, hBa, hfcomp, ContinuousLinearMap.comp_apply]
      simp only [map_smul, smul_eq_mul]
      calc (fderiv ℝ X a).det *
            (h₀ a * (((fderiv ℝ X a).det)⁻¹ * (fderiv ℝ φ (X a)) ((fderiv ℝ X a) (B₀ a))))
          = ((fderiv ℝ X a).det * ((fderiv ℝ X a).det)⁻¹) *
              (h₀ a * (fderiv ℝ φ (X a)) ((fderiv ℝ X a) (B₀ a))) := by ring
        _ = h₀ a * (fderiv ℝ φ (X a)) ((fderiv ℝ X a) (B₀ a)) := by
            rw [mul_inv_cancel₀ hdet.ne', one_mul]
    have hRHS : ∫ x, (4 * Real.pi * G * ρ x) * φ x =
        ∫ a, (4 * Real.pi * G * ρ₀ a) * (φ ∘ X) a := by
      rw [(deformation_integral hX (fun x => (4 * Real.pi * G * ρ x) * φ x)).2]
      refine integral_congr_ae ?_
      filter_upwards [hX.det_pos, hρ] with a hdet hρa
      calc (fderiv ℝ X a).det • ((4 * Real.pi * G * ρ (X a)) * φ (X a))
          = (fderiv ℝ X a).det * (4 * Real.pi * G * (ρ₀ a / (fderiv ℝ X a).det) * φ (X a)) := by
            rw [hρa, smul_eq_mul]
        _ = 4 * Real.pi * G * ((fderiv ℝ X a).det * (ρ₀ a / (fderiv ℝ X a).det)) * φ (X a) := by
            ring
        _ = (4 * Real.pi * G * ρ₀ a) * (φ ∘ X) a := by
            rw [mul_div_cancel₀ _ hdet.ne']; rfl
    rw [hLHS, hRHS]
    exact hload.div_eq.lipschitz_test hLipφX hSuppφX

/-- Proposition 1. -/
theorem prove_proposition_frozen {G : ℝ} {X Y : E3 → E3} (hX : IsDeformation X Y) {ρ₀ ρ : E3 → ℝ} {B₀ B : E3 → E3}
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀) (hρ : CarriesDensity X ρ₀ ρ) (hB : CarriesField X B₀ B) :
    (∀ h₀ h : E3 → ℝ, (∀ᵐ a, h (X a) = h₀ a) → (IsLoading G ρ₀ B₀ h₀ ↔ IsLoading G ρ B h) ∧
      eLpNorm h ∞ volume = eLpNorm h₀ ∞ volume) ∧ bestLoad G ρ B = bestLoad G ρ₀ B₀ := by
  have hY : IsDeformation Y X := isDeformation_symm hX
  have hρ_loc : LocallyIntegrable ρ := locallyIntegrable_of_carriesDensity hX hρ₀ hρ
  have hB_loc : LocallyIntegrable B := locallyIntegrable_of_carriesField hX hB₀ hB
  have hρ_inv : CarriesDensity Y ρ ρ₀ := carriesDensity_symm hX hρ
  have hB_inv : CarriesField Y B B₀ := carriesField_symm hX hB
  have hmain : ∀ h₀ h : E3 → ℝ, (∀ᵐ a, h (X a) = h₀ a) →
      (IsLoading G ρ₀ B₀ h₀ ↔ IsLoading G ρ B h) ∧ eLpNorm h ∞ volume = eLpNorm h₀ ∞ volume := by
    intro h₀ h hh
    have hh_inv : ∀ᵐ x, h₀ (Y x) = h x :=
      (deformation_ae hX).mpr (hh.mono fun a ha => by rw [hX.left_inv a, ha])
    refine ⟨⟨isLoading_of_deformation hX hρ₀ hB₀ hρ hB hh,
      isLoading_of_deformation hY hρ_loc hB_loc hρ_inv hB_inv hh_inv⟩,
      eLpNorm_top_eq_of_deformation hX hh⟩
  refine ⟨hmain, ?_⟩
  unfold bestLoad
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf fun h₀ => ?_
    have hh : ∀ᵐ a, (h₀.1 ∘ Y) (X a) = h₀.1 a :=
      Eventually.of_forall fun a => by simp [hX.left_inv a]
    obtain ⟨hload_iff, hnorm⟩ := hmain h₀.1 (h₀.1 ∘ Y) hh
    calc (⨅ h : {h : E3 → ℝ // IsLoading G ρ B h}, eLpNorm h.1 ∞ volume)
        ≤ eLpNorm (h₀.1 ∘ Y) ∞ volume :=
          iInf_le (fun h : {h : E3 → ℝ // IsLoading G ρ B h} => eLpNorm h.1 ∞ volume)
            ⟨h₀.1 ∘ Y, hload_iff.mp h₀.2⟩
      _ = eLpNorm h₀.1 ∞ volume := hnorm
  · refine le_iInf fun h => ?_
    have hh : ∀ᵐ a, h.1 (X a) = (h.1 ∘ X) a := Eventually.of_forall fun _ => rfl
    obtain ⟨hload_iff, hnorm⟩ := hmain (h.1 ∘ X) h.1 hh
    calc (⨅ h₀ : {h₀ : E3 → ℝ // IsLoading G ρ₀ B₀ h₀}, eLpNorm h₀.1 ∞ volume)
        ≤ eLpNorm (h.1 ∘ X) ∞ volume :=
          iInf_le (fun h₀ : {h₀ : E3 → ℝ // IsLoading G ρ₀ B₀ h₀} => eLpNorm h₀.1 ∞ volume)
            ⟨h.1 ∘ X, hload_iff.mpr h.2⟩
      _ = eLpNorm h.1 ∞ volume := hnorm.symm

end MagneticThreshold

end
