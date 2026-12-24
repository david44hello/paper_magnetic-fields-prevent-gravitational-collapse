/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The inequality of Poincaré on a square -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The interval of the length `L` with its measure. -/
def sideMeasure (L : ℝ) : Measure ℝ := volume.restrict (Ico 0 L)

instance (L : ℝ) : IsFiniteMeasure (sideMeasure L) := ⟨by simp [sideMeasure]⟩

theorem square_measure (L : ℝ) : (volume : Measure (ℝ × ℝ)).restrict (Ico 0 L ×ˢ Ico 0 L) = (sideMeasure L).prod (sideMeasure L) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; rfl

theorem side_const {L : ℝ} (hL : 0 < L) (c : ℝ) : ∫ _, c ∂sideMeasure L = L * c := by
  simp [sideMeasure, measureReal_def, hL.le]

theorem side_integrable (L : ℝ) {h : ℝ → ℝ} (hh : Continuous h) : Integrable h (sideMeasure L) :=
  (hh.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := L))).mono_set Ico_subset_Icc_self

theorem square_integrable (L : ℝ) {h : ℝ × ℝ → ℝ} (hh : Continuous h) : Integrable h ((sideMeasure L).prod (sideMeasure L)) := by
  rw [← square_measure]
  exact (hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L))).mono_set
    (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

theorem side_cauchy {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hh : Continuous h) : (∫ s, h s ∂sideMeasure L) ^ 2 ≤ L * ∫ s, h s ^ 2 ∂sideMeasure L := by
  set I := ∫ s, h s ∂sideMeasure L with hI
  have h1 : 0 ≤ ∫ s, (L * h s - I) ^ 2 ∂sideMeasure L := integral_nonneg fun _ => sq_nonneg _
  have i1 := side_integrable L (hh.pow 2)
  have i2 := side_integrable L hh
  have i3 : Integrable (fun s => L ^ 2 * h s ^ 2) (sideMeasure L) := i1.const_mul _
  have i4 : Integrable (fun s => 2 * L * I * h s) (sideMeasure L) := i2.const_mul _
  have i5 : Integrable (fun s => L ^ 2 * h s ^ 2 - 2 * L * I * h s) (sideMeasure L) := i3.sub i4
  have e : ∀ s, (L * h s - I) ^ 2 = L ^ 2 * h s ^ 2 - 2 * L * I * h s + I ^ 2 := fun s => by ring
  simp_rw [e] at h1
  rw [integral_add i5 (integrable_const _), integral_sub i3 i4, integral_const_mul, integral_const_mul, side_const hL, ← hI] at h1
  have h2 : 0 ≤ L * (L * (∫ s, h s ^ 2 ∂sideMeasure L) - I ^ 2) := by linarith
  have h3 := nonneg_of_mul_nonneg_right h2 hL
  linarith

theorem side_diff {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hc : Continuous f') {x x' : ℝ} (hx : x ∈ Ico 0 L)
    (hx' : x' ∈ Ico 0 L) : (f x - f x') ^ 2 ≤ L * ∫ s, f' s ^ 2 ∂sideMeasure L := by
  have h1 : ∫ s in x'..x, f' s = f x - f x' := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s) (hc.intervalIntegrable _ _)
  have h2 : |f x - f x'| ≤ ∫ s, |f' s| ∂sideMeasure L := by
    rw [← h1]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := f') (a := x') (b := x)).trans ?_
    refine setIntegral_mono_set (s := uIoc x' x) (t := Ico 0 L) (side_integrable L hc.abs) (ae_of_all _ fun _ => abs_nonneg _) ?_
    refine (show uIoc x' x ⊆ Ico 0 L from fun s hs => ?_).eventuallyLE
    rw [mem_uIoc] at hs
    rcases hs with hs | hs
    · exact ⟨hx'.1.trans hs.1.le, hs.2.trans_lt hx.2⟩
    · exact ⟨hx.1.trans hs.1.le, hs.2.trans_lt hx'.2⟩
  have h3 := side_cauchy hL hc.abs
  simp only [sq_abs] at h3
  calc (f x - f x') ^ 2 = |f x - f x'| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ s, |f' s| ∂sideMeasure L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ ≤ _ := h3

/-- The inequality of Poincaré on a square, for functions with the mean zero. -/
theorem square_poincare {L : ℝ} (hL : 0 < L) {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h₀ : ∫ p in Ico 0 L ×ˢ Ico 0 L, g p = 0) :
    ∫ p in Ico 0 L ×ˢ Ico 0 L, g p ^ 2 ≤
      2 * L ^ 2 * ∫ p in Ico 0 L ×ˢ Ico 0 L, (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) := by
  have hmem : ∀ᵐ p ∂(sideMeasure L).prod (sideMeasure L), p ∈ Ico (0 : ℝ) L ×ˢ Ico (0 : ℝ) L := by
    rw [← square_measure]; exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  rw [square_measure] at h₀ ⊢
  set ν := (sideMeasure L).prod (sideMeasure L) with hν
  set g₁ : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (1, 0) with hg₁
  set g₂ : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (0, 1) with hg₂
  have hd := hg.differentiable one_ne_zero
  have c0 : Continuous g := hg.continuous
  have c1 : Continuous g₁ := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have c2 : Continuous g₂ := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have d1 : ∀ y s, HasDerivAt (fun s => g (s, y)) (g₁ (s, y)) s := fun y s =>
    (hd (s, y)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  have d2 : ∀ x t, HasDerivAt (fun t => g (x, t)) (g₂ (x, t)) t := fun x t =>
    (hd (x, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  set A : ℝ → ℝ := fun y => ∫ s, g₁ (s, y) ^ 2 ∂sideMeasure L with hA
  set D : ℝ → ℝ := fun x => ∫ t, g₂ (x, t) ^ 2 ∂sideMeasure L with hD
  have i0 : Integrable g ν := square_integrable L c0
  have i00 : Integrable (fun p => g p ^ 2) ν := square_integrable L (c0.pow 2)
  have i1 : Integrable (fun p => g₁ p ^ 2) ν := square_integrable L (c1.pow 2)
  have i2 : Integrable (fun p => g₂ p ^ 2) ν := square_integrable L (c2.pow 2)
  have iA : Integrable A (sideMeasure L) := i1.integral_prod_right
  have iD : Integrable D (sideMeasure L) := i2.integral_prod_left
  have iA' : Integrable (fun p : ℝ × ℝ => A p.2) ν := iA.comp_snd _
  have iD' : Integrable (fun p : ℝ × ℝ => D p.1) ν := iD.comp_fst _
  have eA : ∫ p, A p.2 ∂ν = L * ∫ p, g₁ p ^ 2 ∂ν := by
    rw [hν, integral_prod _ iA', integral_prod_symm _ i1]
    show ∫ _, (∫ y, A y ∂sideMeasure L) ∂sideMeasure L = _
    rw [side_const hL]
  have eD : ∫ p, D p.1 ∂ν = L * ∫ p, g₂ p ^ 2 ∂ν := by
    rw [hν, integral_prod_symm _ iD', integral_prod _ i2]
    show ∫ _, (∫ x, D x ∂sideMeasure L) ∂sideMeasure L = _
    rw [side_const hL]
  have eν : ∀ c : ℝ, ∫ _, c ∂ν = L ^ 2 * c := fun c => by
    rw [hν, integral_prod _ (integrable_const c)]
    simp only [side_const hL]; ring
  have key : ∀ p ∈ Ico (0 : ℝ) L ×ˢ Ico (0 : ℝ) L, L ^ 2 * g p ^ 2 ≤ 2 * L ^ 3 * A p.2 + 2 * L ^ 2 * ∫ p, g₂ p ^ 2 ∂ν := by
    intro p hp
    have h1 : ∫ q, (g p - g q) ^ 2 ∂ν = L ^ 2 * g p ^ 2 + ∫ q, g q ^ 2 ∂ν := by
      have e : ∀ q, (g p - g q) ^ 2 = g p ^ 2 - 2 * g p * g q + g q ^ 2 := fun q => by ring
      simp_rw [e]
      have j1 : Integrable (fun q => 2 * g p * g q) ν := i0.const_mul _
      have j2 : Integrable (fun q => g p ^ 2 - 2 * g p * g q) ν := (integrable_const _).sub j1
      rw [integral_add j2 i00, integral_sub (integrable_const _) j1, integral_const_mul, h₀, eν]; ring
    have h2 : ∫ q, (g p - g q) ^ 2 ∂ν ≤ ∫ q, (2 * L * A p.2 + 2 * L * D q.1) ∂ν := by
      refine integral_mono_ae (square_integrable L ((continuous_const.sub c0).pow 2)) ((integrable_const _).add (iD'.const_mul _)) ?_
      filter_upwards [hmem] with q hq
      have h3 : (g (p.1, p.2) - g (q.1, p.2)) ^ 2 ≤ L * A p.2 := side_diff hL (d1 p.2) (c1.comp (by fun_prop)) hp.1 hq.1
      have h4 : (g (q.1, p.2) - g (q.1, q.2)) ^ 2 ≤ L * D q.1 := side_diff hL (d2 q.1) (c2.comp (by fun_prop)) hp.2 hq.2
      have h5 : (g p - g q) ^ 2 ≤ 2 * (g (p.1, p.2) - g (q.1, p.2)) ^ 2 + 2 * (g (q.1, p.2) - g (q.1, q.2)) ^ 2 := by
        show (g (p.1, p.2) - g (q.1, q.2)) ^ 2 ≤ _
        nlinarith [sq_nonneg ((g (p.1, p.2) - g (q.1, p.2)) - (g (q.1, p.2) - g (q.1, q.2)))]
      linarith
    have e3 : ∫ q, (2 * L * A p.2 + 2 * L * D q.1) ∂ν = L ^ 2 * (2 * L * A p.2) + 2 * L * (L * ∫ p, g₂ p ^ 2 ∂ν) := by
      rw [integral_add (integrable_const _) (iD'.const_mul _), eν, integral_const_mul, eD]
    rw [h1, e3] at h2
    have h6 : 0 ≤ ∫ q, g q ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    linarith
  have h7 : ∫ p, L ^ 2 * g p ^ 2 ∂ν ≤ ∫ p, (2 * L ^ 3 * A p.2 + 2 * L ^ 2 * ∫ p, g₂ p ^ 2 ∂ν) ∂ν := by
    refine integral_mono_ae (i00.const_mul _) ((iA'.const_mul _).add (integrable_const _)) ?_
    filter_upwards [hmem] with p hp using key p hp
  have e4 : ∫ p, (2 * L ^ 3 * A p.2 + 2 * L ^ 2 * ∫ p, g₂ p ^ 2 ∂ν) ∂ν = 2 * L ^ 3 * (L * ∫ p, g₁ p ^ 2 ∂ν) + L ^ 2 * (2 * L ^ 2 * ∫ p, g₂ p ^ 2 ∂ν) := by
    rw [integral_add (iA'.const_mul _) (integrable_const _), eν, integral_const_mul, eA]
  rw [integral_const_mul, e4] at h7
  rw [integral_add i1 i2]
  have h8 : L ^ 2 * ∫ p, g p ^ 2 ∂ν ≤ L ^ 2 * (2 * L ^ 2 * ((∫ p, g₁ p ^ 2 ∂ν) + ∫ p, g₂ p ^ 2 ∂ν)) := by linarith
  exact le_of_mul_le_mul_left h8 (by positivity)

end MagneticThreshold

end
