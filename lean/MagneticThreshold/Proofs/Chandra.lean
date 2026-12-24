/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Energy

/-! # The largest mass that stiff pressure can hold -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma finrank_E3 : Module.finrank ℝ E3 = 3 := by
  simp [E3, finrank_euclideanSpace_fin]

open scoped Pointwise in
private lemma map_inv_smul_volume {s : ℝ} (hs : 0 < s) :
    Measure.map (fun x : E3 => s⁻¹ • x) volume = ENNReal.ofReal (s ^ 3) • volume := by
  ext A hA
  rw [Measure.map_apply (continuous_const_smul s⁻¹).measurable hA, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun x : E3 => s⁻¹ • x) ⁻¹' A = s • A := by
    ext x
    constructor
    · intro hx
      exact ⟨s⁻¹ • x, hx, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [smul_smul, inv_mul_cancel₀ hs.ne'] using hy
  rw [hpre, Measure.addHaar_smul]
  simp [finrank_E3, abs_of_pos hs]

private lemma integrable_comp_inv_smul {f : E3 → ℝ} (hf : Integrable f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : E3 => f (s⁻¹ • x)) := by
  have h1 : Integrable f (ENNReal.ofReal (s ^ 3) • volume) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  rw [← map_inv_smul_volume hs] at h1
  exact (integrable_map_measure h1.aestronglyMeasurable
    (continuous_const_smul s⁻¹).measurable.aemeasurable).mp h1

private lemma memLp_comp_inv_smul {f : E3 → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) {s : ℝ} (hs : 0 < s) :
    MemLp (fun x : E3 => f (s⁻¹ • x)) p volume := by
  have hnat : ∀ n : ℕ, MemLp f p (((n + 1 : ℕ) : ℝ≥0∞) • (volume : Measure E3)) := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      have heq : (((n + 1 + 1 : ℕ) : ℝ≥0∞) • (volume : Measure E3)) =
          (((n + 1 : ℕ) : ℝ≥0∞) • volume) + volume := by
        ext A _
        simp [Measure.smul_apply, Measure.add_apply, Nat.cast_succ, add_mul]
      rw [heq]
      exact ih.add_measure hf
  let n : ℕ := Nat.ceil (s ^ 3)
  have hcn : ENNReal.ofReal (s ^ 3) ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
    calc ENNReal.ofReal (s ^ 3)
      _ ≤ ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr (Nat.le_succ n)
  have hle : ENNReal.ofReal (s ^ 3) • (volume : Measure E3) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) • (volume : Measure E3) :=
    Measure.le_iff'.mpr fun A => by
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
  have h1 : MemLp f p (ENNReal.ofReal (s ^ 3) • volume) := (hnat n).mono_measure hle
  rw [← map_inv_smul_volume hs] at h1
  exact (memLp_map_measure_iff h1.aestronglyMeasurable
    (continuous_const_smul s⁻¹).measurable.aemeasurable).mp h1

private lemma integral_comp_inv_smul_E3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E3 → F) {s : ℝ} (hs : 0 < s) :
    ∫ x : E3, f (s⁻¹ • x) = s ^ 3 • ∫ x : E3, f x := by
  rw [Measure.integral_comp_inv_smul]
  simp [finrank_E3, abs_of_pos hs]

private lemma gravField_scale (G : ℝ) (ρ : E3 → ℝ) {s : ℝ} (hs : 0 < s) (x : E3) :
    gravField G (fun z => ρ (s⁻¹ • z)) x = s • gravField G ρ (s⁻¹ • x) := by
  unfold gravField
  let g : E3 → E3 := fun u => (s ^ 2)⁻¹ • ((ρ u / ‖s⁻¹ • x - u‖ ^ 3) • (s⁻¹ • x - u))
  have hfn : (fun y : E3 => (ρ (s⁻¹ • y) / ‖x - y‖ ^ 3) • (x - y)) = fun y => g (s⁻¹ • y) := by
    funext y
    dsimp only [g]
    have hxy : x - y = s • (s⁻¹ • x - s⁻¹ • y) := by
      rw [smul_sub, smul_inv_smul₀ hs.ne', smul_inv_smul₀ hs.ne']
    rw [hxy, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, smul_smul, smul_smul]
    congr 1
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    have hss : (s ^ 3)⁻¹ * s = (s ^ 2)⁻¹ := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hs.ne')
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hs.ne'), one_mul,
        show s ^ 3 = s * s ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), mul_one]
    calc _ = ((s ^ 3)⁻¹ * s) * (ρ (s⁻¹ • y) * (‖s⁻¹ • x - s⁻¹ • y‖ ^ 3)⁻¹) := by ring
      _ = (s ^ 2)⁻¹ * (ρ (s⁻¹ • y) * (‖s⁻¹ • x - s⁻¹ • y‖ ^ 3)⁻¹) := by rw [hss]
  rw [hfn, integral_comp_inv_smul_E3 g hs]
  dsimp only [g]
  rw [integral_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hss : s ^ 3 * (s ^ 2)⁻¹ = s := by
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne'), mul_one]
  rw [mul_assoc, hss, mul_comm]

/-- The energy under a change of the length scale. -/
theorem gravEnergy_scale {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {s : ℝ} (hs : 0 < s) :
    IsDensity (fun x => ρ (s⁻¹ • x)) ∧ ∫ x, ρ (s⁻¹ • x) = s ^ 3 * ∫ x, ρ x ∧
      gravEnergy G (fun x => ρ (s⁻¹ • x)) = s ^ 5 * gravEnergy G ρ := by
  refine ⟨⟨fun x => hρ.nonneg _, integrable_comp_inv_smul hρ.integrable hs,
    memLp_comp_inv_smul hρ.memLp hs⟩, ?_, ?_⟩
  · simpa [smul_eq_mul] using integral_comp_inv_smul_E3 ρ hs
  · unfold gravEnergy
    let h : E3 → ℝ := fun u => s ^ 2 * ‖gravField G ρ u‖ ^ 2
    have hnorm : (fun x : E3 => ‖gravField G (fun z => ρ (s⁻¹ • z)) x‖ ^ 2) =
        fun x : E3 => h (s⁻¹ • x) := by
      funext x
      dsimp only [h]
      rw [gravField_scale G ρ hs x, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    rw [hnorm, integral_comp_inv_smul_E3 h hs]
    dsimp only [h]
    rw [smul_eq_mul, integral_const_mul]
    ring

private lemma gravEnergy_eq_zero_of_integral_eq_zero {G : ℝ} {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hm : ∫ x, ρ x = 0) : gravEnergy G ρ = 0 := by
  have hae : ρ =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hρ.nonneg hρ.integrable).mp hm
  have hg : ∀ x, gravField G ρ x = 0 := by
    intro x
    unfold gravField
    have h0 : (fun y : E3 => (ρ y / ‖x - y‖ ^ 3) • (x - y)) =ᵐ[volume] fun _ => (0 : E3) := by
      filter_upwards [hae] with y hy
      simp [hy]
    rw [integral_congr_ae h0, integral_zero, smul_zero]
  simp [gravEnergy, hg]

private lemma gravEnergy_le_of_mem_heldMasses {G κ M : ℝ} (hG : 0 < G) (hκ : 0 < κ)
    (hM : M ∈ heldMasses G κ) (hMpos : 0 < M)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) (hρ4 : Integrable (fun x => ρ x ^ (4 / 3 : ℝ))) :
    |gravEnergy G ρ| ≤ ((∫ x, ρ x) / M) ^ (2 / 3 : ℝ) * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by
  set M' := ∫ x, ρ x with hM'_def
  have hM' : 0 ≤ M' := integral_nonneg hρ.nonneg
  by_cases hM'0 : M' = 0
  · rw [gravEnergy_eq_zero_of_integral_eq_zero hρ hM'0, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg hM' hMpos.le) _)
      (mul_nonneg (by positivity) (integral_nonneg fun x => Real.rpow_nonneg (hρ.nonneg x) _))
  have hM'pos : 0 < M' := lt_of_le_of_ne hM' (Ne.symm hM'0)
  set s := (M / M') ^ (1 / 3 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos (div_pos hMpos hM'pos) _
  have hs3 : s ^ 3 = M / M' := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hMpos hM'pos).le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  obtain ⟨hρs, hρs_mass, hρs_en⟩ := gravEnergy_scale hG hρ hs
  have hρs_mass_eq : ∫ x, ρ (s⁻¹ • x) = M := by
    rw [hρs_mass, ← hM'_def, hs3, div_mul_cancel₀ _ hM'pos.ne']
  have hρs4 : Integrable (fun x : E3 => ρ (s⁻¹ • x) ^ (4 / 3 : ℝ)) :=
    integrable_comp_inv_smul hρ4 hs
  have hρs4_int : ∫ x : E3, ρ (s⁻¹ • x) ^ (4 / 3 : ℝ) = s ^ 3 * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
    simpa [smul_eq_mul] using integral_comp_inv_smul_E3 (fun u => ρ u ^ (4 / 3 : ℝ)) hs
  have hbound := hM.2 (fun x => ρ (s⁻¹ • x)) hρs hρs4 hρs_mass_eq
  rw [hρs_en, hρs4_int, abs_mul, abs_of_pos (pow_pos hs 5)] at hbound
  have hbound' : s ^ 2 * |gravEnergy G ρ| ≤ 3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
    have h1 : s ^ 3 * (s ^ 2 * |gravEnergy G ρ|) ≤ s ^ 3 * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by
      calc s ^ 3 * (s ^ 2 * |gravEnergy G ρ|)
        _ = s ^ 5 * |gravEnergy G ρ| := by ring
        _ ≤ 3 * κ * (s ^ 3 * ∫ x, ρ x ^ (4 / 3 : ℝ)) := hbound
        _ = s ^ 3 * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by ring
    exact le_of_mul_le_mul_left h1 (pow_pos hs 3)
  have hs2 : (s ^ 2)⁻¹ = (M' / M) ^ (2 / 3 : ℝ) := by
    have hs2' : s ^ 2 = (M / M') ^ (2 / 3 : ℝ) := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hMpos hM'pos).le,
        show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
    rw [hs2', ← Real.inv_rpow (div_pos hMpos hM'pos).le, inv_div]
  calc |gravEnergy G ρ|
    _ = (s ^ 2)⁻¹ * (s ^ 2 * |gravEnergy G ρ|) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]
    _ ≤ (s ^ 2)⁻¹ * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound' (inv_nonneg.mpr (sq_nonneg s))
    _ = (M' / M) ^ (2 / 3 : ℝ) * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by rw [hs2]

private lemma young_two_fifths {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ (2 / 5 : ℝ) * v ^ (3 / 5 : ℝ) ≤ 2 / 5 * u + 3 / 5 * v := by
  have h5 : (u ^ (2 / 5 : ℝ) * v ^ (3 / 5 : ℝ)) ^ 5 ≤ (2 / 5 * u + 3 / 5 * v) ^ 5 := by
    have hpow : (u ^ (2 / 5 : ℝ) * v ^ (3 / 5 : ℝ)) ^ 5 = u ^ 2 * v ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hu, ← Real.rpow_mul hv,
        show (2 / 5 : ℝ) * (5 : ℕ) = (2 : ℕ) by norm_num,
        show (3 / 5 : ℝ) * (5 : ℕ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
    rw [hpow]
    have hdiff : (2 / 5 * u + 3 / 5 * v) ^ 5 - u ^ 2 * v ^ 3 =
        (u - v) ^ 2 * (32 * u ^ 3 + 304 * u ^ 2 * v + 1296 * u * v ^ 2 + 243 * v ^ 3) / 3125 := by
      ring
    have hnonneg :
        0 ≤ (u - v) ^ 2 * (32 * u ^ 3 + 304 * u ^ 2 * v + 1296 * u * v ^ 2 + 243 * v ^ 3) / 3125 := by
      positivity
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h5

private lemma integral_rpow_six_fifths_le {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hρ4 : Integrable (fun x => ρ x ^ (4 / 3 : ℝ))) :
    (∫ x, |ρ x| ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤ (∫ x, ρ x) ^ (2 / 3 : ℝ) * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
  have habs : (fun x => |ρ x| ^ (6 / 5 : ℝ)) = fun x => ρ x ^ (6 / 5 : ℝ) := by
    funext x
    rw [abs_of_nonneg (hρ.nonneg x)]
  rw [habs]
  set A := ∫ x, ρ x with hA_def
  set B := ∫ x, ρ x ^ (4 / 3 : ℝ) with hB_def
  have hA : 0 ≤ A := integral_nonneg hρ.nonneg
  have hB : 0 ≤ B := integral_nonneg fun x => Real.rpow_nonneg (hρ.nonneg x) _
  by_cases hA0 : A = 0
  · have hae : ρ =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hρ.nonneg hρ.integrable).mp hA0
    have hae' : (fun x => ρ x ^ (6 / 5 : ℝ)) =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [hae] with x hx
      simp [hx, Real.zero_rpow (by norm_num : (6 / 5 : ℝ) ≠ 0)]
    rw [integral_congr_ae hae', integral_zero, Real.zero_rpow (by norm_num)]
    exact mul_nonneg (Real.rpow_nonneg hA _) hB
  by_cases hB0 : B = 0
  · have hae4 : (fun x => ρ x ^ (4 / 3 : ℝ)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (hρ.nonneg x) _) hρ4).mp hB0
    have hae' : (fun x => ρ x ^ (6 / 5 : ℝ)) =ᵐ[volume] fun _ => (0 : ℝ) := by
      filter_upwards [hae4] with x hx
      have hrx : ρ x = 0 := by
        by_contra hne
        have hpos : 0 < ρ x := lt_of_le_of_ne (hρ.nonneg x) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos _).ne' hx
      simp [hrx, Real.zero_rpow (by norm_num : (6 / 5 : ℝ) ≠ 0)]
    rw [integral_congr_ae hae', integral_zero, Real.zero_rpow (by norm_num)]
    exact mul_nonneg (Real.rpow_nonneg hA _) hB
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hpt : ∀ x, ρ x ^ (6 / 5 : ℝ) / (A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ)) ≤
      2 / 5 * (ρ x / A) + 3 / 5 * (ρ x ^ (4 / 3 : ℝ) / B) := by
    intro x
    have h1 := young_two_fifths (div_nonneg (hρ.nonneg x) hA)
      (div_nonneg (Real.rpow_nonneg (hρ.nonneg x) (4 / 3 : ℝ)) hB)
    have hlhs : (ρ x / A) ^ (2 / 5 : ℝ) * (ρ x ^ (4 / 3 : ℝ) / B) ^ (3 / 5 : ℝ) =
        ρ x ^ (6 / 5 : ℝ) / (A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ)) := by
      rw [Real.div_rpow (hρ.nonneg x) hA, Real.div_rpow (Real.rpow_nonneg (hρ.nonneg x) _) hB,
        ← Real.rpow_mul (hρ.nonneg x),
        show (4 / 3 : ℝ) * (3 / 5 : ℝ) = 4 / 5 by norm_num,
        div_mul_div_comm, ← Real.rpow_add' (hρ.nonneg x) (by norm_num)]
      norm_num
    rwa [hlhs] at h1
  have h_rhs_int : Integrable (fun x => 2 / 5 * (ρ x / A) + 3 / 5 * (ρ x ^ (4 / 3 : ℝ) / B)) :=
    ((hρ.integrable.div_const A).const_mul (2 / 5)).add ((hρ4.div_const B).const_mul (3 / 5))
  have hcont : Continuous (fun t : ℝ => t ^ (6 / 5 : ℝ) / (A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ))) :=
    (continuous_id.rpow_const fun _ => Or.inr (by norm_num)).div_const _
  have h_lhs_meas : AEStronglyMeasurable
      (fun x => ρ x ^ (6 / 5 : ℝ) / (A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ))) volume :=
    hcont.comp_aestronglyMeasurable hρ.integrable.aestronglyMeasurable
  have h_lhs_int : Integrable
      (fun x => ρ x ^ (6 / 5 : ℝ) / (A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ))) :=
    h_rhs_int.mono' h_lhs_meas (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (hρ.nonneg x) _) (by positivity))]
      exact hpt x)
  have hint_le : ∫ x, ρ x ^ (6 / 5 : ℝ) / (A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ)) ≤
      ∫ x, (2 / 5 * (ρ x / A) + 3 / 5 * (ρ x ^ (4 / 3 : ℝ) / B)) :=
    integral_mono h_lhs_int h_rhs_int hpt
  rw [integral_div,
    integral_add ((hρ.integrable.div_const A).const_mul (2 / 5))
      ((hρ4.div_const B).const_mul (3 / 5)),
    integral_const_mul, integral_const_mul, integral_div, integral_div,
    ← hA_def, ← hB_def] at hint_le
  have hrhs_eq : 2 / 5 * (A / A) + 3 / 5 * (B / B) = 1 := by
    rw [div_self hApos.ne', div_self hBpos.ne']
    norm_num
  rw [hrhs_eq] at hint_le
  have hstep : ∫ x, ρ x ^ (6 / 5 : ℝ) ≤ A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ) :=
    (div_le_one (by positivity)).mp hint_le
  calc (∫ x, ρ x ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)
    _ ≤ (A ^ (2 / 5 : ℝ) * B ^ (3 / 5 : ℝ)) ^ (5 / 3 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hρ.nonneg x) _)
            hstep (by norm_num)
    _ = A ^ (2 / 3 : ℝ) * B := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hA, ← Real.rpow_mul hB,
            show (2 / 5 : ℝ) * (5 / 3 : ℝ) = 2 / 3 by norm_num,
            show (3 / 5 : ℝ) * (5 / 3 : ℝ) = 1 by norm_num,
            Real.rpow_one]

private lemma exists_pos_mem_heldMasses {G κ : ℝ} (hG : 0 < G) (hκ : 0 < κ) :
    ∃ M : ℝ, 0 < M ∧ M ∈ heldMasses G κ := by
  obtain ⟨C, hCpos, hC⟩ := gravEnergy_le_const
  set M₀ := (3 * κ / (C * G)) ^ (3 / 2 : ℝ)
  have hM₀_pos : 0 < M₀ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨M₀, hM₀_pos, hM₀_pos.le, fun ρ hρ hρ4 hm => ?_⟩
  calc |gravEnergy G ρ|
    _ ≤ C * G * (∫ x, |ρ x| ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) :=
          hC G ρ hG hρ.integrable hρ.memLp
    _ ≤ C * G * ((∫ x, ρ x) ^ (2 / 3 : ℝ) * ∫ x, ρ x ^ (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_six_fifths_le hρ hρ4) (by positivity)
    _ = (C * G * M₀ ^ (2 / 3 : ℝ)) * ∫ x, ρ x ^ (4 / 3 : ℝ) := by rw [hm]; ring
    _ = 3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
          congr 1
          have hpow : M₀ ^ (2 / 3 : ℝ) = 3 * κ / (C * G) := by
            dsimp only [M₀]
            rw [← Real.rpow_mul (by positivity),
              show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
          rw [hpow, mul_comm, div_mul_cancel₀ _ (mul_pos hCpos hG).ne']

private lemma heldMasses_bddAbove {G κ : ℝ} (hG : 0 < G) (hκ : 0 < κ) :
    BddAbove (heldMasses G κ) := by
  let B : Set E3 := Metric.ball 0 1
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hB_pos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hB_lt_top : volume B < ⊤ := measure_ball_lt_top
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB_lt_top⟩
  let ρ₁ : E3 → ℝ := B.indicator fun _ => (1 : ℝ)
  have hρ₁_nonneg : ∀ x, 0 ≤ ρ₁ x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hρ₁_int : Integrable ρ₁ :=
    (integrable_indicator_iff hB_meas).mpr (integrable_const (1 : ℝ))
  have hρ₁_memLp : MemLp ρ₁ (6 / 5) volume :=
    (memLp_indicator_iff_restrict hB_meas.nullMeasurableSet).mpr (memLp_const (1 : ℝ))
  have hρ₁ : IsDensity ρ₁ := ⟨hρ₁_nonneg, hρ₁_int, hρ₁_memLp⟩
  have hρ₁_rpow : (fun x => ρ₁ x ^ (4 / 3 : ℝ)) = ρ₁ := by
    funext x
    by_cases hx : x ∈ B
    · simp [ρ₁, hx]
    · simp [ρ₁, hx, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have hρ₁_4 : Integrable (fun x => ρ₁ x ^ (4 / 3 : ℝ)) := by
    rw [hρ₁_rpow]; exact hρ₁_int
  have hm₁_eq : ∫ x, ρ₁ x = (volume B).toReal := by
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hm₁_pos : 0 < ∫ x, ρ₁ x := by
    rw [hm₁_eq]
    exact ENNReal.toReal_pos hB_pos.ne' hB_lt_top.ne
  have hinner : ∀ x ∈ B, ENNReal.ofReal (1 / 2) * volume B ≤
      ∫⁻ y, ENNReal.ofReal (ρ₁ x * ρ₁ y / ‖x - y‖) := by
    intro x hx
    have hle : (B \ {x}).indicator (fun _ => ENNReal.ofReal (1 / 2)) ≤
        fun y => ENNReal.ofReal (ρ₁ x * ρ₁ y / ‖x - y‖) := by
      intro y
      by_cases hy : y ∈ B \ {x}
      · simp only [Set.indicator_of_mem hy]
        rcases hy with ⟨hyB, hyx⟩
        have hne : x - y ≠ 0 := sub_ne_zero.mpr fun h => hyx (Set.mem_singleton_iff.mpr h.symm)
        have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
        have hlt : ‖x - y‖ < 2 := by
          have hx1 : ‖x‖ < 1 := by simpa [B] using hx
          have hy1 : ‖y‖ < 1 := by simpa [B] using hyB
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ < 1 + 1 := add_lt_add hx1 hy1
            _ = 2 := by norm_num
        apply ENNReal.ofReal_le_ofReal
        simp only [ρ₁, Set.indicator_of_mem hx, Set.indicator_of_mem hyB, mul_one, one_div]
        exact inv_anti₀ hpos hlt.le
      · simp [hy]
    calc ENNReal.ofReal (1 / 2) * volume B
      _ = ENNReal.ofReal (1 / 2) * volume (B \ {x}) := by
            rw [measure_diff_null (measure_singleton x)]
      _ = ∫⁻ y, (B \ {x}).indicator (fun _ => ENNReal.ofReal (1 / 2)) y := by
            rw [lintegral_indicator_const (hB_meas.diff (measurableSet_singleton x))]
      _ ≤ ∫⁻ y, ENNReal.ofReal (ρ₁ x * ρ₁ y / ‖x - y‖) := lintegral_mono hle
  have houter : ENNReal.ofReal (1 / 2) * volume B * volume B ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ₁ x * ρ₁ y / ‖x - y‖) := by
    have hle : B.indicator (fun _ => ENNReal.ofReal (1 / 2) * volume B) ≤
        fun x => ∫⁻ y, ENNReal.ofReal (ρ₁ x * ρ₁ y / ‖x - y‖) := by
      intro x
      by_cases hx : x ∈ B
      · simpa [hx] using hinner x hx
      · simp [hx]
    calc ENNReal.ofReal (1 / 2) * volume B * volume B
      _ = ∫⁻ x, B.indicator (fun _ => ENNReal.ofReal (1 / 2) * volume B) x := by
            rw [lintegral_indicator_const hB_meas]
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ₁ x * ρ₁ y / ‖x - y‖) := lintegral_mono hle
  have hW₁_pos : 0 < |gravEnergy G ρ₁| := by
    by_contra hle
    push_neg at hle
    have h0 : ENNReal.ofReal |gravEnergy G ρ₁| = 0 := ENNReal.ofReal_eq_zero.mpr hle
    rw [gravEnergy_double hG hρ₁] at h0
    have hpos_lhs : 0 < ENNReal.ofReal (G / 2) * (ENNReal.ofReal (1 / 2) * volume B * volume B) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hB_pos.ne').ne'
          hB_pos.ne').ne'
    have hle_zero : ENNReal.ofReal (G / 2) * (ENNReal.ofReal (1 / 2) * volume B * volume B) ≤ 0 := by
      calc ENNReal.ofReal (G / 2) * (ENNReal.ofReal (1 / 2) * volume B * volume B)
        _ ≤ ENNReal.ofReal (G / 2) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ₁ x * ρ₁ y / ‖x - y‖) := by
              gcongr
        _ = 0 := h0
    exact lt_irrefl 0 (hpos_lhs.trans_le hle_zero)
  set m₁ := ∫ x, ρ₁ x
  set T₁ := 3 * κ * ∫ x, ρ₁ x ^ (4 / 3 : ℝ)
  set W₁ := |gravEnergy G ρ₁|
  have hm₁_pos' : 0 < m₁ := hm₁_pos
  have hW₁_pos' : 0 < W₁ := hW₁_pos
  have hT₁_pos : 0 < T₁ := by
    dsimp only [T₁]
    rw [hρ₁_rpow]
    positivity
  refine ⟨m₁ * (T₁ / W₁) ^ (3 / 2 : ℝ), fun M hM => ?_⟩
  by_cases hM0 : M = 0
  · rw [hM0]; positivity
  have hMpos : 0 < M := lt_of_le_of_ne hM.1 (Ne.symm hM0)
  have hW_le : W₁ ≤ (m₁ / M) ^ (2 / 3 : ℝ) * T₁ :=
    gravEnergy_le_of_mem_heldMasses hG hκ hM hMpos hρ₁ hρ₁_4
  have h1 : W₁ / T₁ ≤ (m₁ / M) ^ (2 / 3 : ℝ) := (div_le_iff₀ hT₁_pos).mpr hW_le
  have h2 : (W₁ / T₁) ^ (3 / 2 : ℝ) ≤ m₁ / M := by
    calc (W₁ / T₁) ^ (3 / 2 : ℝ)
      _ ≤ ((m₁ / M) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = m₁ / M := by
            rw [← Real.rpow_mul (by positivity),
              show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h3 : M * (W₁ / T₁) ^ (3 / 2 : ℝ) ≤ m₁ := by
    have := mul_le_mul_of_nonneg_right h2 hMpos.le
    rw [div_mul_cancel₀ _ hMpos.ne', mul_comm] at this
    exact this
  have h4 : M ≤ m₁ / (W₁ / T₁) ^ (3 / 2 : ℝ) := (le_div_iff₀ (by positivity)).mpr h3
  have h5 : m₁ / (W₁ / T₁) ^ (3 / 2 : ℝ) = m₁ * (T₁ / W₁) ^ (3 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.inv_rpow (by positivity), inv_div]
  linarith

theorem prove_chandrasekhar {G κ : ℝ} (hG : 0 < G) (hκ : 0 < κ) :
    0 < chandraMass G κ ∧ IsGreatest (heldMasses G κ) (chandraMass G κ) ∧
      ∀ ρ : E3 → ℝ, IsDensity ρ → Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) →
        |gravEnergy G ρ| ≤ ((∫ x, ρ x) / chandraMass G κ) ^ (2 / 3 : ℝ) * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by
  obtain ⟨M₀, hM₀_pos, hM₀_mem⟩ := exists_pos_mem_heldMasses hG hκ
  have hbdd : BddAbove (heldMasses G κ) := heldMasses_bddAbove hG hκ
  have hCh_pos : 0 < chandraMass G κ :=
    lt_of_lt_of_le hM₀_pos (le_csSup hbdd hM₀_mem)
  have hCh_mem : chandraMass G κ ∈ heldMasses G κ := by
    refine ⟨hCh_pos.le, fun ρ hρ hρ4 hm => ?_⟩
    set T := 3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ) with hT_def
    have hT_nonneg : 0 ≤ T :=
      mul_nonneg (by positivity) (integral_nonneg fun x => Real.rpow_nonneg (hρ.nonneg x) _)
    by_contra hlt
    push_neg at hlt
    by_cases hT0 : T = 0
    · have hle := gravEnergy_le_of_mem_heldMasses hG hκ hM₀_mem hM₀_pos hρ hρ4
      rw [← hT_def, hT0, mul_zero] at hle
      linarith
    have hTpos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
    set r := |gravEnergy G ρ| / T
    have hr1 : 1 < r := (one_lt_div hTpos).mpr hlt
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hr32 : 1 < r ^ (3 / 2 : ℝ) := Real.one_lt_rpow hr1 (by norm_num)
    have hsub : chandraMass G κ / r ^ (3 / 2 : ℝ) < sSup (heldMasses G κ) :=
      div_lt_self hCh_pos hr32
    obtain ⟨M, hM, hltM⟩ := exists_lt_of_lt_csSup ⟨M₀, hM₀_mem⟩ hsub
    have hMpos : 0 < M := lt_trans (by positivity) hltM
    have hdiv : chandraMass G κ / M < r ^ (3 / 2 : ℝ) :=
      (div_lt_iff₀ hMpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hltM)
    have hpow : (chandraMass G κ / M) ^ (2 / 3 : ℝ) < r := by
      calc (chandraMass G κ / M) ^ (2 / 3 : ℝ)
        _ < (r ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
              Real.rpow_lt_rpow (by positivity) hdiv (by norm_num)
        _ = r := by
              rw [← Real.rpow_mul hr_pos.le,
                show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hmul : (chandraMass G κ / M) ^ (2 / 3 : ℝ) * T < |gravEnergy G ρ| := by
      calc (chandraMass G κ / M) ^ (2 / 3 : ℝ) * T
        _ < r * T := mul_lt_mul_of_pos_right hpow hTpos
        _ = |gravEnergy G ρ| := div_mul_cancel₀ _ hTpos.ne'
    have hle := gravEnergy_le_of_mem_heldMasses hG hκ hM hMpos hρ hρ4
    rw [hm, ← hT_def] at hle
    linarith
  exact ⟨hCh_pos, ⟨hCh_mem, fun M hM => le_csSup hbdd hM⟩,
    fun ρ hρ hρ4 => gravEnergy_le_of_mem_heldMasses hG hκ hCh_mem hCh_pos hρ hρ4⟩

end MagneticThreshold

end
