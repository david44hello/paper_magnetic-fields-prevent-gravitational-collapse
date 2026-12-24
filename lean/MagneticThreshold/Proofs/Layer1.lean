/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.LayerDiv
public import MagneticThreshold.Proofs.LayerCut

/-! # The energy identity of a layer (Theorem 9) -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {G L B₀ S Z₀ : ℝ} {ρ : E3 → ℝ} {B : E3 → E3}

/-- The algebra of the energy density at one point: `f = -h B - g` with `g = V - K e_z`. -/
theorem layer_density_identity (b V : E3) (B₀ H K t : ℝ) :
    ‖(V - K • ez) + t • (b + B₀ • ez)‖ ^ 2 + (H ^ 2 - t ^ 2) * ‖b + B₀ • ez‖ ^ 2 =
      ((H * B₀) ^ 2 - K ^ 2 + H ^ 2 * ‖b‖ ^ 2 - ‖V‖ ^ 2) + 2 * H ^ 2 * B₀ * b 2 + 2 * K * V 2 -
        2 * ⟪V, -(t • (b + B₀ • ez)) + (-V + K • ez)⟫ + 2 * K * (-(t • (b + B₀ • ez)) + (-V + K • ez)) 2 := by
  have h0 : ez 0 = 0 := by simp [ez_apply]
  have h1 : ez 1 = 0 := by simp [ez_apply]
  have h2 : ez 2 = 1 := by simp [ez_apply]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
    smul_eq_mul, h0, h1, h2, RCLike.inner_apply, conj_trivial]
  ring

/-- The mean of the vertical part of the difference field is zero. -/
theorem layerDiff_mean (hG : 0 < G) (hL : 0 < L) (hB₀ : 0 < B₀) (hl : IsLayer L B₀ S Z₀ ρ B) {H : ℝ} (hH : H * B₀ = 2 * Real.pi * G * S)
    {h : E3 → ℝ} (hh : IsLoading G ρ B h) (hper : IsLayerPeriodic L h) (hbound : ∀ᵐ x, |h x| ≤ H) {u : E3 → ℝ} {V : E3 → E3}
    (hu : IsLayerPotential G L ρ u V) : ∀ᵐ z, planeMean L (fun x => layerDiff G L ρ B h V x 2) z = 0 := by
  have hV : LocallyIntegrable V := hu.div_eq.1
  have e : (fun x => layerDiff G L ρ B h V x 2) = fun x => -(h x * B x 2) + (-V x 2 + layerK G L ρ (x 2)) := by
    funext x; simp [layerDiff, ez_apply]
  have l1 : LocallyIntegrable fun x => h x * B x 2 := by simpa using coord_locallyIntegrable hh.div_eq.1 2
  have l2 : LocallyIntegrable fun x => V x 2 := coord_locallyIntegrable hV 2
  have l3 : LocallyIntegrable fun x : E3 => layerK G L ρ (x 2) := by
    have := coord_locallyIntegrable (layerK_div hG hL hl).1 2
    simpa [ez_apply] using this
  have l1' : LocallyIntegrable fun x => -(h x * B x 2) := l1.neg
  have l2' : LocallyIntegrable fun x => -V x 2 := l2.neg
  rw [e]
  filter_upwards [hl.mean_load hG hL hB₀ hH hh hper hbound, hu.mean_grad hL hV, planeMean_add (L := L) l1' (l2'.add l3), planeMean_add (L := L) l2' l3]
    with z h1 h2 h3 h4
  have h3' : planeMean L (fun x => -(h x * B x 2) + (-V x 2 + layerK G L ρ (x 2))) z =
      planeMean L (fun x => -(h x * B x 2)) z + planeMean L (fun x => -V x 2 + layerK G L ρ (x 2)) z := h3
  rw [h3', h4, planeMean_neg, planeMean_neg, h1, h2, planeMean_height hL]
  ring

/-- The part of the energy density that is integrable on the whole cell, and its integral. -/
theorem layer_energy_integral (hG : 0 < G) (hL : 0 < L) (hl : IsLayer L B₀ S Z₀ ρ B) {lam : ℝ} {H : ℝ} (hH : H * B₀ = 2 * Real.pi * G * S)
    (hH2 : H ^ 2 = G * lam ^ 2) {u : E3 → ℝ} {V : E3 → E3} (hu : IsLayerPotential G L ρ u V) :
    IntegrableOn (fun x => (H * B₀) ^ 2 - layerK G L ρ (x 2) ^ 2 + H ^ 2 * ‖B x - B₀ • ez‖ ^ 2 - ‖V x‖ ^ 2) (layerCell L) ∧
      ∫ x in layerCell L, ((H * B₀) ^ 2 - layerK G L ρ (x 2) ^ 2 + H ^ 2 * ‖B x - B₀ • ez‖ ^ 2 - ‖V x‖ ^ 2) =
        8 * Real.pi * G * (lam ^ 2 * layerMagEnergy L B₀ B + layerEnergy G L ρ V) := by
  obtain ⟨e1, e2⟩ := signMass_energy (planeMean_nonneg hL hl.nonneg) (planeMean_integrable hl.integrable) hl.mean_support
  rw [hl.integral_mean hL] at e1 e2
  have e : (fun z => (H * B₀) ^ 2 - layerK G L ρ z ^ 2) = fun z => (2 * Real.pi * G) ^ 2 * (S ^ 2 - signMass (planeMean L ρ) z ^ 2) := by
    funext z; rw [hH, layerK]; ring
  have i1 : Integrable (fun z => (H * B₀) ^ 2 - layerK G L ρ z ^ 2) := by rw [e]; exact e1.const_mul _
  have j1 : IntegrableOn (fun x : E3 => (H * B₀) ^ 2 - layerK G L ρ (x 2) ^ 2) (layerCell L) := integrableOn_height i1
  have j2 : IntegrableOn (fun x => ‖B x - B₀ • ez‖ ^ 2) (layerCell L) :=
    (memLp_two_iff_integrable_sq_norm hl.field_sq.aestronglyMeasurable).mp hl.field_sq
  have j2' : IntegrableOn (fun x => H ^ 2 * ‖B x - B₀ • ez‖ ^ 2) (layerCell L) := j2.const_mul _
  have j3 : IntegrableOn (fun x => ‖V x‖ ^ 2) (layerCell L) :=
    (memLp_two_iff_integrable_sq_norm hu.grad_memLp.aestronglyMeasurable).mp hu.grad_memLp
  have j12 : IntegrableOn (fun x => (H * B₀) ^ 2 - layerK G L ρ (x 2) ^ 2 + H ^ 2 * ‖B x - B₀ • ez‖ ^ 2) (layerCell L) := Integrable.add j1 j2'
  refine ⟨Integrable.sub j12 j3, ?_⟩
  rw [integral_sub j12 j3, integral_add j1 j2', integral_const_mul,
    integral_height hL (f := fun z => (H * B₀) ^ 2 - layerK G L ρ z ^ 2) i1, e, integral_const_mul, e2, hH2, layerMagEnergy, layerEnergy]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem integral_split5 {μ : Measure E3} {P a b c d : E3 → ℝ} (hP : Integrable P μ) (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) : Integrable (fun x => P x + a x + b x - 2 * c x + d x) μ ∧
      ∫ x, (P x + a x + b x - 2 * c x + d x) ∂μ = (∫ x, P x ∂μ) + (∫ x, a x ∂μ) + (∫ x, b x ∂μ) - 2 * (∫ x, c x ∂μ) + ∫ x, d x ∂μ := by
  have h1 : Integrable (fun x => P x + a x) μ := hP.add ha
  have h2 : Integrable (fun x => P x + a x + b x) μ := h1.add hb
  have h3 : Integrable (fun x => 2 * c x) μ := hc.const_mul 2
  have h4 : Integrable (fun x => P x + a x + b x - 2 * c x) μ := h2.sub h3
  exact ⟨h4.add hd, by rw [integral_add h4 hd, integral_sub h2 h3, integral_add h1 hb, integral_add hP ha, integral_const_mul]⟩

/-- Theorem 9. -/
theorem prove_layer {G L B₀ S Z₀ lam : ℝ} (hG : 0 < G) (hL : 0 < L) (hB₀ : 0 < B₀) {ρ : E3 → ℝ} {B : E3 → E3} (hlayer : IsLayer L B₀ S Z₀ ρ B)
    (hlam : lam * muCrit G = S / B₀) {h : E3 → ℝ} (hh : IsLoading G ρ B h) (hper : IsLayerPeriodic L h) (hbound : ∀ᵐ x, |h x| ≤ √G * lam)
    {u : E3 → ℝ} {V : E3 → E3} (hu : IsLayerPotential G L ρ u V) :
    IntegrableOn (fun x => ‖layerField G L ρ V x + h x • B x‖ ^ 2) (layerCell L) ∧
    IntegrableOn (fun x => (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2) (layerCell L) ∧
    8 * Real.pi * G * (lam ^ 2 * layerMagEnergy L B₀ B + layerEnergy G L ρ V) =
      (∫ x in layerCell L, ‖layerField G L ρ V x + h x • B x‖ ^ 2) + ∫ x in layerCell L, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 ∧
    0 ≤ (∫ x in layerCell L, ‖layerField G L ρ V x + h x • B x‖ ^ 2) + ∫ x in layerCell L, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 := by
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ, H = √G * lam := ⟨_, rfl⟩
  have hsG : 0 < √G := Real.sqrt_pos.mpr hG
  have hsG2 : √G * √G = G := Real.mul_self_sqrt hG.le
  have hH2 : H ^ 2 = G * lam ^ 2 := by rw [hHdef, mul_pow, sq √G, hsG2]
  have hH : H * B₀ = 2 * Real.pi * G * S := by
    rw [muCrit, mul_one_div, div_eq_div_iff (by positivity) hB₀.ne'] at hlam
    rw [hHdef]
    calc √G * lam * B₀ = √G * (lam * B₀) := by ring
      _ = 2 * Real.pi * (√G * √G) * S := by rw [hlam]; ring
      _ = _ := by rw [hsG2]
  rw [← hHdef] at hbound
  rw [← hH2]
  set μ : Measure E3 := volume.restrict (layerCell L) with hμ
  -- the fields
  obtain ⟨CB, hCB⟩ := hlayer.field_bounded
  obtain ⟨k1, k2, -, -⟩ := layerK_facts hG hL hlayer
  have hKm : Measurable fun x : E3 => layerK G L ρ (x 2) := k1.comp (by fun_prop)
  have hBm : AEStronglyMeasurable B volume := hlayer.field_div.1.aestronglyMeasurable
  have hhm : AEStronglyMeasurable h volume := hh.bounded.aestronglyMeasurable
  have hu₂ : LocSq u := locSq_of_cell hL hu.periodic hu.memLp
  have hV₂ : LocSq V := locSq_of_cell hL hu.grad_periodic hu.grad_memLp
  have hhB : ∀ᵐ x, ‖h x • B x‖ ≤ H * CB := by
    filter_upwards [hbound] with x hx
    rw [norm_smul]
    exact mul_le_mul hx (hCB x) (norm_nonneg _) ((abs_nonneg _).trans hx)
  have hKe : ∀ x : E3, ‖layerK G L ρ (x 2) • ez‖ ≤ 2 * Real.pi * G * S := fun x => by rw [norm_smul, norm_ez, mul_one]; exact k2 _
  set f : E3 → E3 := layerDiff G L ρ B h V with hf
  have hf₂ : LocSq f := (locSq_of_bound (hhm.smul hBm) hhB).neg.add (hV₂.neg.add (locSq_of_bound (hKm.aestronglyMeasurable.smul_const ez) (ae_of_all _ hKe)))
  have hfp : IsLayerPeriodic L f := layerDiff_periodic hlayer hper hu.grad_periodic
  have hfd : HasWeakDiv f 0 := layerDiff_div hG hL hlayer hh hu
  have hfl := coord_locallyIntegrable hfd.1 2
  have hfm := layerDiff_mean hG hL hB₀ hlayer hH hh hper hbound hu
  -- the vertical part of `b`
  have hbl : LocallyIntegrable fun x => B x 2 + -B₀ := (coord_locallyIntegrable hlayer.field_div.1 2).add (locallyIntegrable_const _)
  have hbm : ∀ᵐ z, planeMean L (fun x => B x 2 + -B₀) z = 0 := by
    filter_upwards [hlayer.mean_field hL, planeMean_add (L := L) (coord_locallyIntegrable hlayer.field_div.1 2) (locallyIntegrable_const (-B₀))] with z h1 h2
    rw [h2, h1, planeMean_const hL, add_neg_cancel]
  have hVl := coord_locallyIntegrable hu.div_eq.1 2
  have hVm := hu.mean_grad hL hu.div_eq.1
  -- the density
  set q₁ : E3 → ℝ := fun x => ‖layerField G L ρ V x + h x • B x‖ ^ 2 with hq₁
  set q₂ : E3 → ℝ := fun x => (H ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 with hq₂
  set P : E3 → ℝ := fun x => (H * B₀) ^ 2 - layerK G L ρ (x 2) ^ 2 + H ^ 2 * ‖B x - B₀ • ez‖ ^ 2 - ‖V x‖ ^ 2 with hP
  obtain ⟨hPi, hPe⟩ := layer_energy_integral hG hL hlayer (lam := lam) hH hH2 hu
  have hpoint : ∀ x, q₁ x + q₂ x = P x + 2 * H ^ 2 * B₀ * (B x 2 + -B₀) + 2 * layerK G L ρ (x 2) * V x 2 - 2 * ⟪V x, f x⟫ + 2 * layerK G L ρ (x 2) * f x 2 := by
    intro x
    have h1 := layer_density_identity (B x - B₀ • ez) (V x) B₀ H (layerK G L ρ (x 2)) (h x)
    rw [sub_add_cancel] at h1
    have h2 : (B x - B₀ • ez) 2 = B x 2 + -B₀ := by simp [ez_apply, sub_eq_add_neg]
    rw [h2] at h1
    exact h1
  have hq₁m : AEStronglyMeasurable q₁ μ := by
    have h1 : AEStronglyMeasurable (fun x => layerField G L ρ V x + h x • B x) volume :=
      ((hu.div_eq.1.aestronglyMeasurable).sub (hKm.aestronglyMeasurable.smul_const ez)).add (hhm.smul hBm)
    exact (h1.norm.pow 2).restrict
  have hq₂m : AEStronglyMeasurable q₂ μ := ((aestronglyMeasurable_const.sub (hhm.pow 2)).mul (hBm.norm.pow 2)).restrict
  have h0₁ : ∀ x, 0 ≤ q₁ x := fun x => sq_nonneg _
  have h0₂ : ∀ᵐ x ∂μ, 0 ≤ q₂ x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hbound] with x hx
    have : h x ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact mul_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨χ, C, hχ⟩ := exists_cutoff
  have hK2 : ∀ z, |2 * layerK G L ρ z| ≤ 2 * (2 * Real.pi * G * S) := fun z => by
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (k2 z) two_pos.le
  -- the integrals with the cut-off functions
  have hcut : ∀ n, IntegrableOn (fun x => χ n (x 2) * (q₁ x + q₂ x)) (layerCell L) ∧
      ∫ x in layerCell L, χ n (x 2) * (q₁ x + q₂ x) = (∫ x in layerCell L, χ n (x 2) * P x) + 2 * ∫ x in layerCell L, deriv (χ n) (x 2) * (u x * f x 2) := by
    intro n
    have hc := (hχ.smooth n).continuous
    have i0 : IntegrableOn (fun x => χ n (x 2) * P x) (layerCell L) :=
      Integrable.bdd_mul (c := 1) hPi (hc.comp (by fun_prop : Continuous fun x : E3 => x 2)).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (hχ.nonneg n _)]; exact hχ.le_one n _)
    obtain ⟨i1, j1⟩ := zero_mean_integral hL hbl hbm (k := fun _ => 2 * H ^ 2 * B₀) measurable_const (fun _ => le_rfl) hc (hχ.compact n)
    obtain ⟨i2, j2⟩ := zero_mean_integral hL hVl hVm (k := fun z => 2 * layerK G L ρ z) (k1.const_mul 2) hK2 hc (hχ.compact n)
    obtain ⟨i4, j4⟩ := zero_mean_integral hL hfl hfm (k := fun z => 2 * layerK G L ρ z) (k1.const_mul 2) hK2 hc (hχ.compact n)
    have i3 : IntegrableOn (fun x => χ n (x 2) * ⟪V x, f x⟫) (layerCell L) := integrableOn_cell_height_mul (hV₂.inner hf₂) hc (hχ.compact n)
    have j3 := cell_gradient_test hL hu.periodic hu.grad_periodic hfp hu₂ hV₂ hf₂ hu.weak_grad.2 hfd (hχ.smooth n) (hχ.compact n)
    obtain ⟨i5, j5⟩ := integral_split5 i0 i1 i2 i3 i4
    have e : (fun x => χ n (x 2) * (q₁ x + q₂ x)) = fun x => χ n (x 2) * P x + χ n (x 2) * (2 * H ^ 2 * B₀ * (B x 2 + -B₀)) +
        χ n (x 2) * (2 * layerK G L ρ (x 2) * V x 2) - 2 * (χ n (x 2) * ⟪V x, f x⟫) + χ n (x 2) * (2 * layerK G L ρ (x 2) * f x 2) := by
      funext x; rw [hpoint x]; ring
    refine ⟨by rw [e]; exact i5, ?_⟩
    rw [e, j5, j1, j2, j3, j4]
    ring
  -- the limit
  have hw : AEStronglyMeasurable (fun x => f x 2) μ := hfl.aestronglyMeasurable.restrict
  have hV2' : MemLp (fun x => V x 2) 2 μ := coord_memLp hu.grad_memLp 2
  have hwb : ∀ᵐ x ∂μ, |f x 2| ≤ (H * CB + 2 * Real.pi * G * S) + |V x 2| := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hhB] with x hx
    have h1 : f x 2 = -((h x • B x) 2) + (-V x 2 + (layerK G L ρ (x 2) • ez) 2) := by simp [hf, layerDiff]
    have h2 := (abs_apply_le (h x • B x) 2).trans hx
    have h3 := (abs_apply_le (layerK G L ρ (x 2) • ez) 2).trans (hKe x)
    rw [h1]
    calc _ ≤ |-((h x • B x) 2)| + |-V x 2 + (layerK G L ρ (x 2) • ez) 2| := abs_add_le _ _
      _ ≤ |-((h x • B x) 2)| + (|-V x 2| + |(layerK G L ρ (x 2) • ez) 2|) := by gcongr; exact abs_add_le _ _
      _ ≤ _ := by rw [abs_neg, abs_neg]; linarith
  have hlim : Tendsto (fun n => ∫ x in layerCell L, χ n (x 2) * (q₁ x + q₂ x)) atTop (𝓝 (∫ x in layerCell L, P x)) := by
    have h1 := (hχ.tendsto_integral hPi).add ((hχ.tendsto_deriv hu.memLp hw hV2' hwb).const_mul 2)
    rw [mul_zero, add_zero] at h1
    exact h1.congr fun n => ((hcut n).2).symm
  obtain ⟨hqi, hqe⟩ := hχ.integrable_of_tendsto (hq₁m.add hq₂m) (by filter_upwards [h0₂] with x hx; exact add_nonneg (h0₁ x) hx) (fun n => (hcut n).1) hlim
  have r1 : IntegrableOn q₁ (layerCell L) := by
    refine Integrable.mono' hqi hq₁m ?_
    filter_upwards [h0₂] with x hx
    rw [Real.norm_of_nonneg (h0₁ x)]; simp only [Pi.add_apply]; linarith
  have r2 : IntegrableOn q₂ (layerCell L) := by
    refine Integrable.mono' hqi hq₂m ?_
    filter_upwards [h0₂] with x hx
    rw [Real.norm_of_nonneg hx]; simp only [Pi.add_apply]; linarith [h0₁ x]
  refine ⟨r1, r2, ?_, add_nonneg (integral_nonneg h0₁) (integral_nonneg_of_ae h0₂)⟩
  rw [← hPe, ← hqe]
  exact integral_add r1 r2

end MagneticThreshold

end
