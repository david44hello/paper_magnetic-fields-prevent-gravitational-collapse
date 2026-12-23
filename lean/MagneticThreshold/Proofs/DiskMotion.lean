/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Proposition 2: the motions of the disk -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The angle function of the explicit collapse, `θ + sin θ cos θ`. -/
private def dmP (θ : ℝ) : ℝ := θ + Real.sin θ * Real.cos θ

private lemma dmP_zero : dmP 0 = 0 := by
  unfold dmP; rw [Real.sin_zero, zero_mul, add_zero]

private lemma dmP_half : dmP (Real.pi / 2) = Real.pi / 2 := by
  unfold dmP; rw [Real.cos_pi_div_two, mul_zero, add_zero]

private lemma dmP_strictMono : StrictMono dmP := by
  intro x y hxy
  have hd : 0 < y - x := sub_pos.2 hxy
  have h1 : Real.sin (y - x) < y - x := Real.sin_lt hd
  have h2 : -(y - x) < Real.sin (y - x) := by
    rcases le_total (y - x) Real.pi with h | h
    · have := Real.sin_nonneg_of_nonneg_of_le_pi hd.le h
      linarith
    · have h3 := Real.neg_one_le_sin (y - x)
      have h4 := Real.pi_gt_three
      linarith
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  have hid : Real.sin y * Real.cos y - Real.sin x * Real.cos x
      = Real.sin (y - x) * Real.cos (y + x) := by
    rw [Real.sin_sub, Real.cos_add]
    linear_combination (-(Real.sin y * Real.cos y)) * hx + (Real.sin x * Real.cos x) * hy
  have hc1 := Real.neg_one_le_cos (y + x)
  have hc2 := Real.cos_le_one (y + x)
  have h5 : -(y - x) < Real.sin (y - x) * Real.cos (y + x) := by
    rcases le_total 0 (Real.sin (y - x)) with h | h
    · have := mul_nonneg h (by linarith : 0 ≤ Real.cos (y + x) + 1)
      linarith
    · have := mul_nonneg (neg_nonneg.2 h) (by linarith : 0 ≤ 1 - Real.cos (y + x))
      linarith
  unfold dmP
  linarith

private lemma dmP_hasDerivAt (θ : ℝ) : HasDerivAt dmP (2 * (Real.cos θ * Real.cos θ)) θ := by
  have h := (hasDerivAt_id' θ).fun_add ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_cos θ))
  have hs := Real.sin_sq_add_cos_sq θ
  exact h.congr_deriv (by linear_combination -hs)

private lemma dmP_continuous : Continuous dmP :=
  continuous_iff_continuousAt.2 fun θ => (dmP_hasDerivAt θ).continuousAt

private lemma dmP_surjective : Function.Surjective dmP := by
  intro y
  have hb : ∀ x, -1 ≤ Real.sin x * Real.cos x ∧ Real.sin x * Real.cos x ≤ 1 := by
    intro x
    have hs := Real.sin_sq_add_cos_sq x
    have h1 := sq_nonneg (Real.sin x + Real.cos x)
    have h2 := sq_nonneg (Real.sin x - Real.cos x)
    constructor <;> nlinarith
  have h := mem_range_of_exists_le_of_exists_ge (c := y) dmP_continuous
    ⟨y - 1, by unfold dmP; linarith [(hb (y - 1)).2]⟩
    ⟨y + 1, by unfold dmP; linarith [(hb (y + 1)).1]⟩
  exact h

private lemma dm_exists_inv : ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ (∀ y, dmP (g y) = y) ∧
    ∀ x, g (dmP x) = x := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective dmP dmP_strictMono dmP_surjective
  exact ⟨e.symm, e.symm.continuous, e.symm.strictMono, fun y => e.apply_symm_apply y,
    fun x => e.symm_apply_apply x⟩

private lemma dm_energy {k T a₀ v : ℝ} {a a' : ℝ → ℝ} (h : IsDiskMotion k T a a' a₀ v)
    {t : ℝ} (ht : t ∈ Ico 0 T) : a' t * a' t / 2 - k / a t = v * v / 2 - k / a₀ := by
  have hsub : ∀ x ∈ Icc 0 t, x ∈ Ico 0 T := fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩
  have hd : ∀ x ∈ Ico 0 T, HasDerivWithinAt (fun s => a' s * a' s / 2 - k / a s) 0 (Ici 0) x := by
    intro x hx
    have hp := h.pos x hx
    have h1 := ((h.second x hx).fun_mul (h.second x hx)).div_const 2
    have h2 := (hasDerivWithinAt_const x (Ici 0) k).fun_div (h.deriv x hx) hp.ne'
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hc : ContinuousOn (fun s => a' s * a' s / 2 - k / a s) (Icc 0 t) := fun x hx =>
    (hd x (hsub x hx)).continuousWithinAt.mono fun y hy => hy.1
  have h3 := constant_of_has_deriv_right_zero hc
    (fun x hx => (hd x (hsub x ⟨hx.1, hx.2.le⟩)).mono (Ici_subset_Ici.2 hx.1)) t ⟨ht.1, le_rfl⟩
  have h4 : a' t * a' t / 2 - k / a t = a' 0 * a' 0 / 2 - k / a 0 := h3
  rw [h.start.1, h.start.2] at h4
  exact h4

private lemma dm_alg1 (a₀ S : ℝ) {c C : ℝ} (hc : c ≠ 0) (hC : C ≠ 0) :
    a₀ * (-S * ((2 * (C * C))⁻¹ * (1 / c)) * C + C * (-S * ((2 * (C * C))⁻¹ * (1 / c))))
      = -(a₀ / c) * (S / C) := by
  first
    | (field_simp; done)
    | (field_simp; ring)

private lemma dm_alg2 {k a₀ c C S : ℝ} (ha₀ : a₀ ≠ 0) (hc : c ≠ 0) (hC : C ≠ 0)
    (hck : c ^ 2 * (2 * k) = a₀ ^ 3) (hsc : S ^ 2 + C ^ 2 = 1) :
    -(a₀ / c) * ((C * ((2 * (C * C))⁻¹ * (1 / c)) * C - S * (-S * ((2 * (C * C))⁻¹ * (1 / c))))
      / C ^ 2) = -k / (a₀ * (C * C)) ^ 2 := by
  have h2c : 2 * c ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  have hkk : k = a₀ ^ 3 / (2 * c ^ 2) := by
    rw [eq_div_iff h2c]
    linarith
  have h5 : C * ((2 * (C * C))⁻¹ * (1 / c)) * C - S * (-S * ((2 * (C * C))⁻¹ * (1 / c)))
      = (2 * (C * C))⁻¹ * (1 / c) := by
    linear_combination ((2 * (C * C))⁻¹ * (1 / c)) * hsc
  rw [h5, hkk]
  first
    | (field_simp; done)
    | (field_simp; ring)

private lemma dm_explicit {k a₀ c : ℝ} (ha₀ : 0 < a₀) (hc : 0 < c)
    (hck : c ^ 2 * (2 * k) = a₀ ^ 3) {g : ℝ → ℝ} (hg : Continuous g) (hmono : StrictMono g)
    (hr : ∀ y, dmP (g y) = y) (hl : ∀ x, g (dmP x) = x) :
    IsDiskMotion k (Real.pi / 2 * c) (fun t => a₀ * (Real.cos (g (t / c)) * Real.cos (g (t / c))))
      (fun t => -(a₀ / c) * (Real.sin (g (t / c)) / Real.cos (g (t / c)))) a₀ 0 := by
  have hg0 : g 0 = 0 := by
    have := hl 0
    rwa [dmP_zero] at this
  have hgh : g (Real.pi / 2) = Real.pi / 2 := by
    have := hl (Real.pi / 2)
    rwa [dmP_half] at this
  have hcos : ∀ t ∈ Ico 0 (Real.pi / 2 * c), 0 < Real.cos (g (t / c)) := by
    intro t ht
    have h1 : 0 ≤ t / c := div_nonneg ht.1 hc.le
    have h2 : t / c < Real.pi / 2 := (div_lt_iff₀ hc).2 ht.2
    have h3 := hmono.monotone h1
    have h4 := hmono h2
    rw [hg0] at h3
    rw [hgh] at h4
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h4⟩
  have hθ : ∀ t ∈ Ico 0 (Real.pi / 2 * c), HasDerivAt (fun s => g (s / c))
      ((2 * (Real.cos (g (t / c)) * Real.cos (g (t / c))))⁻¹ * (1 / c)) t := by
    intro t ht
    have hp := hcos t ht
    have hp2 : 2 * (Real.cos (g (t / c)) * Real.cos (g (t / c))) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero hp.ne' hp.ne')
    have h1 : HasDerivAt g (2 * (Real.cos (g (t / c)) * Real.cos (g (t / c))))⁻¹ (t / c) :=
      HasDerivAt.of_local_left_inverse hg.continuousAt (dmP_hasDerivAt (g (t / c)))
        hp2 (Eventually.of_forall hr)
    have h2 : HasDerivAt (fun s : ℝ => s / c) (1 / c) t := (hasDerivAt_id' t).div_const c
    exact HasDerivAt.comp (h₂ := g) (h := fun s : ℝ => s / c) t h1 h2
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · show a₀ * (Real.cos (g (0 / c)) * Real.cos (g (0 / c))) = a₀
    rw [zero_div, hg0, Real.cos_zero, mul_one, mul_one]
  · show -(a₀ / c) * (Real.sin (g (0 / c)) / Real.cos (g (0 / c))) = 0
    rw [zero_div, hg0, Real.sin_zero, zero_div, mul_zero]
  · intro t ht
    have hp := hcos t ht
    exact mul_pos ha₀ (mul_pos hp hp)
  · intro t ht
    have hp := hcos t ht
    have hC := (hθ t ht).cos
    exact HasDerivAt.hasDerivWithinAt (((hC.fun_mul hC).const_mul a₀).congr_deriv
      (dm_alg1 a₀ (Real.sin (g (t / c))) hc.ne' hp.ne'))
  · intro t ht
    have hp := hcos t ht
    have hC := (hθ t ht).cos
    have hS := (hθ t ht).sin
    exact HasDerivAt.hasDerivWithinAt (((hS.fun_div hC hp.ne').const_mul (-(a₀ / c))).congr_deriv
      (dm_alg2 ha₀.ne' hc.ne' hp.ne' hck (Real.sin_sq_add_cos_sq (g (t / c)))))

private lemma dm_eq {k T a₀ c : ℝ} (hk : 0 < k) (ha₀ : 0 < a₀) (hc : 0 < c)
    (hck : c ^ 2 * (2 * k) = a₀ ^ 3) {g : ℝ → ℝ} (hl : ∀ x, g (dmP x) = x)
    {a a' : ℝ → ℝ} (h : IsDiskMotion k T a a' a₀ 0) {t : ℝ} (ht : t ∈ Ico 0 T) :
    a t = a₀ * (Real.cos (g (t / c)) * Real.cos (g (t / c))) := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have hg0 : g 0 = 0 := by
      have := hl 0
      rwa [dmP_zero] at this
    rw [← h0, zero_div, hg0, Real.cos_zero, h.start.1, mul_one, mul_one]
  have hIco : ∀ x ∈ Ioo 0 T, x ∈ Ico 0 T := fun x hx => ⟨hx.1.le, hx.2⟩
  have hca : ∀ x, x < T → ContinuousOn a (Icc 0 x) := fun x hx y hy =>
    (h.deriv y ⟨hy.1, lt_of_le_of_lt hy.2 hx⟩).continuousWithinAt.mono fun z hz => hz.1
  have hca' : ∀ x, x < T → ContinuousOn a' (Icc 0 x) := fun x hx y hy =>
    (h.second y ⟨hy.1, lt_of_le_of_lt hy.2 hx⟩).continuousWithinAt.mono fun z hz => hz.1
  have hneg : ∀ x ∈ Ioo 0 T, a' x < 0 := by
    intro x hx
    obtain ⟨d, hd, e⟩ := exists_hasDerivAt_eq_slope a' (fun s => -k / a s ^ 2) hx.1 (hca' x hx.2)
      (fun y hy => (h.second y ⟨hy.1.le, hy.2.trans hx.2⟩).hasDerivAt (Ici_mem_nhds hy.1))
    have hp := h.pos d ⟨hd.1.le, hd.2.trans hx.2⟩
    have e1 : -k / a d ^ 2 = (a' x - a' 0) / (x - 0) := e
    have e2 : -k / a d ^ 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hk) (pow_pos hp 2)
    rw [h.start.2, sub_zero, sub_zero] at e1
    by_contra hcon
    have e3 : 0 ≤ a' x / x := div_nonneg (not_lt.1 hcon) hx.1.le
    linarith
  have hu : ∀ x ∈ Ioo 0 T, 0 < √(a x / a₀) ∧ √(a x / a₀) < 1 ∧
      a x = a₀ * (√(a x / a₀) * √(a x / a₀)) := by
    intro x hx
    have hp := h.pos x (hIco x hx)
    have he := dm_energy h (hIco x hx)
    have hlt : a x < a₀ := by
      by_contra hcon
      have h1 : k / a x ≤ k / a₀ := div_le_div_of_nonneg_left hk.le ha₀ (not_lt.1 hcon)
      have h2 := mul_pos_of_neg_of_neg (hneg x hx) (hneg x hx)
      linarith
    have hq : 0 < a x / a₀ := div_pos hp ha₀
    have hq1 : a x / a₀ < 1 := (div_lt_one ha₀).2 hlt
    have hs : √(a x / a₀) * √(a x / a₀) = a x / a₀ := Real.mul_self_sqrt hq.le
    refine ⟨Real.sqrt_pos.2 hq, ?_, ?_⟩
    · by_contra hcon
      have h3 := not_lt.1 hcon
      nlinarith
    · rw [hs]
      field_simp
  have hF : ∀ x ∈ Ioo 0 T,
      HasDerivAt (fun s => dmP (Real.arccos (√(a s / a₀)))) (1 / c) x := by
    intro x hx
    obtain ⟨u0, u1, ua⟩ := hu x hx
    have um : -1 < √(a x / a₀) := by linarith
    have hp := h.pos x (hIco x hx)
    have hn := hneg x hx
    have he := dm_energy h (hIco x hx)
    have hda : HasDerivAt a (a' x) x := (h.deriv x (hIco x hx)).hasDerivAt (Ici_mem_nhds hx.1)
    have h1 : HasDerivAt (fun s => √(a s / a₀)) (a' x / a₀ / (2 * √(a x / a₀))) x :=
      (hda.div_const a₀).sqrt (div_pos hp ha₀).ne'
    have h2 : HasDerivAt Real.arccos (-(1 / √(1 - √(a x / a₀) ^ 2))) (√(a x / a₀)) :=
      Real.hasDerivAt_arccos um.ne' u1.ne
    have h3 : HasDerivAt (fun s => Real.arccos (√(a s / a₀)))
        (-(1 / √(1 - √(a x / a₀) ^ 2)) * (a' x / a₀ / (2 * √(a x / a₀)))) x :=
      HasDerivAt.comp (h₂ := Real.arccos) (h := fun s => √(a s / a₀)) x h2 h1
    have h4 : HasDerivAt dmP (2 * (√(a x / a₀) * √(a x / a₀))) (Real.arccos (√(a x / a₀))) := by
      have h5 := dmP_hasDerivAt (Real.arccos (√(a x / a₀)))
      rwa [Real.cos_arccos um.le u1.le] at h5
    have h6 : HasDerivAt (fun s => dmP (Real.arccos (√(a s / a₀))))
        (2 * (√(a x / a₀) * √(a x / a₀)) *
          (-(1 / √(1 - √(a x / a₀) ^ 2)) * (a' x / a₀ / (2 * √(a x / a₀))))) x :=
      HasDerivAt.comp (h₂ := dmP) (h := fun s => Real.arccos (√(a s / a₀))) x h4 h3
    refine h6.congr_deriv ?_
    generalize √(a x / a₀) = u at *
    have hw1 : 0 < 1 - u ^ 2 := by nlinarith
    have hw2 : √(1 - u ^ 2) * √(1 - u ^ 2) = 1 - u ^ 2 := Real.mul_self_sqrt hw1.le
    have hw0 : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 hw1
    generalize √(1 - u ^ 2) = w at *
    generalize a' x = b at *
    rw [ua] at he
    have hb : b * b = 2 * (k / (a₀ * (u * u)) - k / a₀) := by linarith
    have hb2 : b * b * (u * u) * a₀ = 2 * k * (w * w) := by
      rw [hb, hw2]
      first
        | (field_simp; done)
        | (field_simp; ring)
    have hprod : 0 < c * u * (-b) := mul_pos (mul_pos hc u0) (neg_pos.2 hn)
    have hwa : 0 < w * a₀ := mul_pos hw0 ha₀
    have hz : (c * u * (-b) - w * a₀) * ((c * u * (-b) + w * a₀) * a₀) = 0 := by
      linear_combination c ^ 2 * hb2 + (w * w) * hck
    have hkey : c * u * (-b) - w * a₀ = 0 := by
      rcases mul_eq_zero.1 hz with h7 | h7
      · exact h7
      · exact absurd h7 (mul_pos (add_pos hprod hwa) ha₀).ne'
    have h8 : 2 * (u * u) * (-(1 / w) * (b / a₀ / (2 * u))) = u * (-b) / (w * a₀) := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [h8, div_eq_div_iff hwa.ne' hc.ne']
    linarith
  have hcF : ContinuousOn (fun s => dmP (Real.arccos (√(a s / a₀)))) (Icc 0 t) :=
    (dmP_continuous.comp (Real.continuous_arccos.comp Real.continuous_sqrt)).comp_continuousOn
      ((hca t ht.2).div_const a₀)
  obtain ⟨d, hd, e⟩ := exists_hasDerivAt_eq_slope (fun s => dmP (Real.arccos (√(a s / a₀))))
    (fun _ => 1 / c) h0 hcF (fun y hy => hF y ⟨hy.1, hy.2.trans ht.2⟩)
  have e1 : 1 / c = (dmP (Real.arccos (√(a t / a₀))) - dmP (Real.arccos (√(a 0 / a₀)))) /
      (t - 0) := e
  rw [h.start.1, div_self ha₀.ne', Real.sqrt_one, Real.arccos_one, dmP_zero, sub_zero, sub_zero,
    eq_div_iff h0.ne'] at e1
  have e2 : t / c = dmP (Real.arccos (√(a t / a₀))) := by
    rw [← e1]
    ring
  obtain ⟨u0, u1, ua⟩ := hu t ⟨h0, ht.2⟩
  have um : -1 ≤ √(a t / a₀) := by linarith
  rw [e2, hl, Real.cos_arccos um u1.le]
  exact ua

private lemma dm_free {T a₀ v : ℝ} {a a' : ℝ → ℝ} (h : IsDiskMotion 0 T a a' a₀ v)
    {t : ℝ} (ht : t ∈ Ico 0 T) : a t = a₀ + v * t := by
  have hv : ∀ x ∈ Ico 0 T, a' x = v := by
    intro x hx
    have hc : ContinuousOn a' (Icc 0 x) := fun y hy =>
      (h.second y ⟨hy.1, lt_of_le_of_lt hy.2 hx.2⟩).continuousWithinAt.mono fun z hz => hz.1
    have hd : ∀ y ∈ Ico 0 x, HasDerivWithinAt a' 0 (Ici y) y := fun y hy =>
      ((h.second y ⟨hy.1, hy.2.trans hx.2⟩).mono (Ici_subset_Ici.2 hy.1)).congr_deriv (by simp)
    have h1 : a' x = a' 0 := constant_of_has_deriv_right_zero hc hd x ⟨hx.1, le_rfl⟩
    rw [h1, h.start.2]
  have hd : ∀ x ∈ Ico 0 T, HasDerivWithinAt (fun s => a s - v * s) 0 (Ici 0) x := by
    intro x hx
    have h1 : HasDerivWithinAt (fun s : ℝ => v * s) (v * 1) (Ici 0) x :=
      ((hasDerivAt_id' x).const_mul v).hasDerivWithinAt
    exact ((h.deriv x hx).fun_sub h1).congr_deriv (by rw [hv x hx, mul_one, sub_self])
  have hc : ContinuousOn (fun s => a s - v * s) (Icc 0 t) := fun y hy =>
    (hd y ⟨hy.1, lt_of_le_of_lt hy.2 ht.2⟩).continuousWithinAt.mono fun z hz => hz.1
  have h3 : a t - v * t = a 0 - v * 0 := constant_of_has_deriv_right_zero hc
    (fun y hy => (hd y ⟨hy.1, hy.2.trans ht.2⟩).mono (Ici_subset_Ici.2 hy.1)) t ⟨ht.1, le_rfl⟩
  rw [h.start.1] at h3
  linarith

private lemma dm_collapse_case {k a₀ : ℝ} (hk : 0 < k) (ha₀ : 0 < a₀) :
    (∃ a a', IsDiskMotion k (Real.pi / 2 * √(a₀ ^ 3 / (2 * k))) a a' a₀ 0) ∧
      ∀ T a a', IsDiskMotion k T a a' a₀ 0 → T ≤ Real.pi / 2 * √(a₀ ^ 3 / (2 * k)) ∧
        (T = Real.pi / 2 * √(a₀ ^ 3 / (2 * k)) → Tendsto a (𝓝[<] T) (𝓝 0)) := by
  have hq : 0 < a₀ ^ 3 / (2 * k) := by positivity
  have hc : 0 < √(a₀ ^ 3 / (2 * k)) := Real.sqrt_pos.2 hq
  have hck : √(a₀ ^ 3 / (2 * k)) ^ 2 * (2 * k) = a₀ ^ 3 := by
    rw [Real.sq_sqrt hq.le]
    field_simp
  generalize √(a₀ ^ 3 / (2 * k)) = c at *
  obtain ⟨g, hg, hmono, hr, hl⟩ := dm_exists_inv
  have hTc : 0 < Real.pi / 2 * c := mul_pos (by linarith [Real.pi_pos]) hc
  have hend : a₀ * (Real.cos (g (Real.pi / 2 * c / c)) * Real.cos (g (Real.pi / 2 * c / c)))
      = 0 := by
    have h1 := hl (Real.pi / 2)
    rw [dmP_half] at h1
    have h2 : Real.pi / 2 * c / c = Real.pi / 2 := by
      rw [div_eq_iff hc.ne']
    rw [h2, h1, Real.cos_pi_div_two, mul_zero, mul_zero]
  refine ⟨⟨_, _, dm_explicit ha₀ hc hck hg hmono hr hl⟩, ?_⟩
  intro T a a' h
  refine ⟨?_, ?_⟩
  · by_contra hcon
    have hmem : Real.pi / 2 * c ∈ Ico 0 T := ⟨hTc.le, not_le.1 hcon⟩
    have h1 := h.pos _ hmem
    rw [dm_eq hk ha₀ hc hck hl h hmem, hend] at h1
    exact lt_irrefl _ h1
  · intro hT
    have hcont : Continuous fun s : ℝ =>
        a₀ * (Real.cos (g (s / c)) * Real.cos (g (s / c))) := by
      have h1 : Continuous fun s : ℝ => Real.cos (g (s / c)) :=
        Real.continuous_cos.comp (hg.comp (continuous_id.div_const c))
      exact continuous_const.mul (h1.mul h1)
    have h2 : Tendsto (fun s : ℝ => a₀ * (Real.cos (g (s / c)) * Real.cos (g (s / c))))
        (𝓝[<] T) (𝓝 (a₀ * (Real.cos (g (T / c)) * Real.cos (g (T / c))))) :=
      (hcont.tendsto T).mono_left nhdsWithin_le_nhds
    have h3 : a₀ * (Real.cos (g (T / c)) * Real.cos (g (T / c))) = 0 := by
      rw [hT]
      exact hend
    rw [h3] at h2
    refine h2.congr' ?_
    have hT0 : 0 < T := by
      rw [hT]
      exact hTc
    filter_upwards [Ioo_mem_nhdsLT hT0] with s hs
    exact (dm_eq hk ha₀ hc hck hl h ⟨hs.1.le, hs.2⟩).symm

private lemma dm_critical_case {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∀ T, IsDiskMotion 0 T (fun _ => a₀) (fun _ => 0) a₀ 0) ∧
      (∀ v : ℝ, v < 0 → IsDiskMotion 0 (a₀ / -v) (fun t => a₀ + v * t) (fun _ => v) a₀ v) ∧
      ∀ v : ℝ, v < 0 → ∀ T a a', IsDiskMotion 0 T a a' a₀ v →
        T ≤ a₀ / -v ∧ ∀ t ∈ Ico 0 T, a t = a₀ + v * t := by
  refine ⟨?_, ?_, ?_⟩
  · intro T
    refine ⟨⟨rfl, rfl⟩, fun _ _ => ha₀, fun t _ => hasDerivWithinAt_const t (Ici 0) a₀, ?_⟩
    intro t _
    exact (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr_deriv (by simp)
  · intro v hv
    refine ⟨⟨?_, rfl⟩, ?_, ?_, ?_⟩
    · show a₀ + v * 0 = a₀
      rw [mul_zero, add_zero]
    · intro t ht
      have h1 : t * -v < a₀ := (lt_div_iff₀ (neg_pos.2 hv)).1 ht.2
      show 0 < a₀ + v * t
      linarith
    · intro t _
      have h1 : HasDerivAt (fun s : ℝ => a₀ + v * s) (v * 1) t :=
        ((hasDerivAt_id' t).const_mul v).const_add a₀
      exact (h1.congr_deriv (mul_one v)).hasDerivWithinAt
    · intro t _
      exact (hasDerivWithinAt_const t (Ici 0) v).congr_deriv (by simp)
  · intro v hv T a a' h
    refine ⟨?_, fun t ht => dm_free h ht⟩
    by_contra hcon
    have hv' : 0 < -v := neg_pos.2 hv
    have hmem : a₀ / -v ∈ Ico 0 T := ⟨(div_pos ha₀ hv').le, not_le.1 hcon⟩
    have h1 := h.pos _ hmem
    rw [dm_free h hmem] at h1
    have h2 : a₀ = a₀ / -v * -v := (div_eq_iff hv'.ne').1 rfl
    have h3 : v * (a₀ / -v) = -(a₀ / -v * -v) := by
      rw [mul_neg, neg_neg, mul_comm]
    rw [h3, ← h2] at h1
    linarith

private lemma dm_bounce_case {k a₀ : ℝ} (hk : k < 0) (ha₀ : 0 < a₀) (v : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ T a a', IsDiskMotion k T a a' a₀ v → ∀ t ∈ Ico 0 T, c ≤ a t := by
  have hm : 0 < -k := neg_pos.2 hk
  have hE : 0 < v * v / 2 + -k / a₀ := by
    have h1 : 0 < -k / a₀ := div_pos hm ha₀
    have h2 := mul_self_nonneg v
    linarith
  refine ⟨-k / (v * v / 2 + -k / a₀), div_pos hm hE, ?_⟩
  intro T a a' h t ht
  have hp := h.pos t ht
  have he := dm_energy h ht
  have h3 : -k / a t ≤ v * v / 2 + -k / a₀ := by
    have h4 := mul_self_nonneg (a' t)
    have h5 : -k / a t = -(k / a t) := neg_div _ _
    have h6 : -k / a₀ = -(k / a₀) := neg_div _ _
    rw [h5, h6]
    linarith
  have h7 := (div_le_iff₀ hp).1 h3
  exact (div_le_iff₀ hE).2 (h7.trans_eq (mul_comm _ _))

private lemma dm_rate_pos {G lam M : ℝ} (hG : 0 < G) (hM : 0 < M) (h : 1 < lam) :
    0 < diskRate G lam M := by
  have h0 : 0 < lam := by linarith
  have h1 : 1 / lam ^ 2 < 1 := (div_lt_one (pow_pos h0 2)).2 (by nlinarith)
  have h2 : 0 < 1 - 1 / lam ^ 2 := sub_pos.2 h1
  have h3 : 0 < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  unfold diskRate
  exact mul_pos (mul_pos (mul_pos h3 h2) hG) hM

private lemma dm_rate_neg {G lam M : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M)
    (h : lam < 1) : diskRate G lam M < 0 := by
  have h1 : 1 < 1 / lam ^ 2 :=
    (one_lt_div (pow_pos hlam 2)).2 (by nlinarith [mul_pos hlam (sub_pos.2 h)])
  have h2 : 0 < 1 / lam ^ 2 - 1 := sub_pos.2 h1
  have h3 : 0 < 3 * Real.pi / 4 := by linarith [Real.pi_pos]
  have h4 : 0 < 3 * Real.pi / 4 * (1 / lam ^ 2 - 1) * G * M :=
    mul_pos (mul_pos (mul_pos h3 h2) hG) hM
  have h5 : diskRate G lam M = -(3 * Real.pi / 4 * (1 / lam ^ 2 - 1) * G * M) := by
    unfold diskRate
    ring
  rw [h5]
  exact neg_neg_of_pos h4

private lemma dm_rate_one (G M : ℝ) : diskRate G 1 M = 0 := by
  unfold diskRate
  norm_num

theorem prove_disk_motion {G lam M a₀ : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M) (ha₀ : 0 < a₀) :
    (1 < lam → (∃ a a', IsDiskMotion (diskRate G lam M) (Real.pi / 2 * √(a₀ ^ 3 / (2 * diskRate G lam M))) a a' a₀ 0) ∧
      ∀ T a a', IsDiskMotion (diskRate G lam M) T a a' a₀ 0 → T ≤ Real.pi / 2 * √(a₀ ^ 3 / (2 * diskRate G lam M)) ∧
        (T = Real.pi / 2 * √(a₀ ^ 3 / (2 * diskRate G lam M)) → Tendsto a (𝓝[<] T) (𝓝 0))) ∧
    (lam = 1 → (∀ T, IsDiskMotion (diskRate G lam M) T (fun _ => a₀) (fun _ => 0) a₀ 0) ∧
      (∀ v : ℝ, v < 0 → IsDiskMotion (diskRate G lam M) (a₀ / -v) (fun t => a₀ + v * t) (fun _ => v) a₀ v) ∧
      ∀ v : ℝ, v < 0 → ∀ T a a', IsDiskMotion (diskRate G lam M) T a a' a₀ v → T ≤ a₀ / -v ∧ ∀ t ∈ Ico 0 T, a t = a₀ + v * t) ∧
    (lam < 1 → ∀ v : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ T a a', IsDiskMotion (diskRate G lam M) T a a' a₀ v → ∀ t ∈ Ico 0 T, c ≤ a t) := by
  refine ⟨fun h => dm_collapse_case (dm_rate_pos hG hM h) ha₀, fun h => ?_,
    fun h v => dm_bounce_case (dm_rate_neg hG hlam hM h) ha₀ v⟩
  subst h
  rw [dm_rate_one]
  exact dm_critical_case ha₀

end MagneticThreshold

end
