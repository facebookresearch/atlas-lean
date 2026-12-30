/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet energy between two levels

For a small increment `t`, compare the expansion of the superlevel at `s` with the
set of points where `s` lies between `u` and `u + t L`. Integrating in `s` first
costs at most `t` times the integral of `L`. We take `L` just above the norm of
the derivative.
-/

open MeasureTheory Set Metric Filter
open scoped Pointwise ENNReal Topology ContDiff

noncomputable section

namespace MathlibExt.Analysis.AsymmetricCapacity

variable {n : ℕ}

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma integrate_slices {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {a b P : ℝ} (hp : 0 ≤ P) {u L : X → ℝ} (hu : Measurable u)
    (hL : Measurable L) (hL₀ : ∀ x, 0 ≤ L x) (hLi : Integrable L μ)
    (h : ∀ s ∈ Ioo a b, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (t * P) ≤ μ {x | u x < s ∧ s ≤ u x + t * L x}) :
    P * (b - a) ≤ ∫ x, L x ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ioo a b)
  let D (t : ℝ) := {p : ℝ × X | u p.2 < p.1 ∧ p.1 ≤ u p.2 + t * L p.2}
  have hD (t) : MeasurableSet (D t) :=
    (measurableSet_lt (hu.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst ((hu.comp measurable_snd).add
        (measurable_const.mul (hL.comp measurable_snd))))
  let f (t s : ℝ) := (ENNReal.ofReal t)⁻¹ * μ (Prod.mk s ⁻¹' D t)
  have hf (t) : Measurable (f t) :=
    measurable_const.mul (measurable_measure_prodMk_left (hD t))
  have hlow : ∀ᵐ s ∂ν, ENNReal.ofReal P ≤ liminf (fun t ↦ f t s) (𝓝[>] 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine le_liminf_of_le (h := ?_)
    filter_upwards [h s hs, self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    rw [ENNReal.ofReal_mul ht0.le] at ht
    refine le_trans ?_ (mul_le_mul_right ht (ENNReal.ofReal t)⁻¹)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht0).ne'
      ENNReal.ofReal_ne_top, one_mul]
  have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∫⁻ s, f t s ∂ν) ≤ ENNReal.ofReal (∫ x, L x ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    unfold f
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left (hD t)),
      ← Measure.prod_apply (hD t), Measure.prod_apply_symm (hD t),
      ofReal_integral_eq_lintegral_ofReal hLi (Eventually.of_forall hL₀)]
    have haux : (∫⁻ x, ν ((fun s ↦ (s, x)) ⁻¹' D t) ∂μ) ≤
        ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (L x) ∂μ := by
      rw [← lintegral_const_mul _ hL.ennreal_ofReal]
      refine lintegral_mono fun x ↦ ?_
      change ν (Ioc (u x) (u x + t * L x)) ≤ _
      refine le_trans (Measure.restrict_le_self (s := Ioo a b) (μ := volume) _) ?_
      rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_mul ht0.le]
    refine (mul_le_mul_right haux (ENNReal.ofReal t)⁻¹).trans ?_
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht0).ne'
      ENNReal.ofReal_ne_top, one_mul]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hL₀)).mp
  have hc : (∫⁻ _s, ENNReal.ofReal P ∂ν) = ENNReal.ofReal (P * (b - a)) := by
    rw [lintegral_const, ENNReal.ofReal_mul hp, ← Real.volume_Ioo, Measure.restrict_apply_univ]
  rw [← hc]
  exact (lintegral_mono_ae hlow).trans ((lintegral_liminf_le hf).trans
    (liminf_le_of_frequently_le hup.frequently))

private lemma increments {u : V n → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {a s ρ : ℝ} (ha : a < s) (hρ : 0 < ρ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ {z | s ≤ u z} + closedBall 0 t,
      a ≤ u x ∧ s ≤ u x + t * (‖fderiv ℝ u x‖ + ρ) := by
  obtain ⟨d, hd, h₁⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hu.continuous) _ (sub_pos.mpr ha)
  obtain ⟨e, he, h₂⟩ := Metric.uniformContinuous_iff.mp
    ((hs.fderiv ℝ).norm.uniformContinuous_of_continuous
      (hu.continuous_fderiv (by simp)).norm) _ hρ
  filter_upwards [Ioo_mem_nhdsGT hd, Ioo_mem_nhdsGT he] with t ht ht'
  rintro x ⟨y, hy, z, hz, rfl⟩
  have hy' : s ≤ u y := hy
  have hdist : dist y (y + z) ≤ t := by simpa [dist_eq_norm] using hz
  have ht0 := ht.1
  have hdiff : ‖u y - u (y + z)‖ ≤ (‖fderiv ℝ u (y + z)‖ + ρ) * ‖y - (y + z)‖ := by
    refine (convex_closedBall (y + z) t).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun _ _ ↦ hu.differentiable (by simp) _) ?_ (mem_closedBall_self ht0.le) hdist
    intro w hw
    have h := h₂ (show dist w (y + z) < e from (mem_closedBall.mp hw).trans_lt ht'.2)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have hmin := h₁ (hdist.trans_lt ht.2)
  rw [Real.dist_eq] at hmin
  rw [← dist_eq_norm y (y + z), Real.norm_eq_abs] at hdiff
  change a ≤ u (y + z) ∧ s ≤ u (y + z) + t * (‖fderiv ℝ u (y + z)‖ + ρ)
  refine ⟨by linarith [(abs_lt.mp hmin).2], ?_⟩
  linarith only [hy', (le_abs_self _).trans (hdiff.trans
    (mul_le_mul_of_nonneg_left hdist (by positivity)))]

private lemma strip_gradient {u : V n → ℝ} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u)
    {a b P : ℝ} (ha : 0 < a) (hp : 0 ≤ P)
    (h : ∀ s ∈ Ioo a b, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      volume.real {z | s ≤ u z} + t * P ≤ volume.real ({z | s ≤ u z} + closedBall 0 t)) :
    P * (b - a) ≤ ∫ x in {z | a ≤ u z} \ {z | b ≤ u z}, ‖fderiv ℝ u x‖ := by
  let D := {z | a ≤ u z} \ {z | b ≤ u z}
  let g := fun x ↦ ‖fderiv ℝ u x‖
  have hK : IsCompact {z | a ≤ u z} :=
    hs.isCompact_preimage hu.continuous isClosed_Ici (not_le.mpr ha)
  have hD : volume D ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hK.measure_lt_top.ne
  have hg : Continuous g := (hu.continuous_fderiv (by simp)).norm
  have hi : IntegrableOn g D volume := (hg.continuousOn.integrableOn_compact hK).mono_set
    sdiff_subset
  have hn : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), P * (b - a) ≤ (∫ x in D, g x) + volume.real D * ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ' : 0 < ρ := hρ
    have hi' : IntegrableOn (fun x ↦ ρ) D volume := integrableOn_const hD
    have hconst : volume.real D * ρ = ∫ _x in D, ρ := by rw [setIntegral_const, smul_eq_mul]
    rw [hconst, ← integral_add hi hi']
    refine integrate_slices (volume.restrict D) hp hu.continuous.measurable
      (hg.add continuous_const).measurable (fun _ ↦ add_nonneg (norm_nonneg _) hρ'.le)
        (Integrable.add hi hi') ?_
    intro s hsb
    have hA : IsCompact {z | s ≤ u z} := hs.isCompact_preimage hu.continuous isClosed_Ici
      (not_le.mpr (ha.trans hsb.1))
    filter_upwards [h s hsb, increments hu hs hsb.1 hρ', self_mem_nhdsWithin] with t ht he ht₀
    let A := {z | s ≤ u z}
    let W := A + closedBall 0 t
    have hW : IsCompact W := hA.add (isCompact_closedBall _ _)
    have hsub : A ⊆ W := fun x hx ↦ ⟨x, hx, 0, mem_closedBall_self (le_of_lt ht₀), add_zero x⟩
    have hd : t * P ≤ volume.real (W \ A) := by
      rw [measureReal_sdiff hsub hA.measurableSet hW.measure_lt_top.ne]
      exact le_sub_iff_add_le'.mpr ht
    refine (ENNReal.ofReal_le_ofReal hd).trans ?_
    have hm : MeasurableSet {x | u x < s ∧ s ≤ u x + t * (g x + ρ)} :=
      (measurableSet_lt hu.continuous.measurable measurable_const).inter
        (measurableSet_le measurable_const (hu.continuous.measurable.add
          (measurable_const.mul (hg.add continuous_const).measurable)))
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top_of_subset sdiff_subset
      hW.measure_lt_top.ne), Measure.restrict_apply hm]
    refine measure_mono ?_
    rintro x ⟨hx, hxa⟩
    have hx' : u x < s := lt_of_not_ge hxa
    exact ⟨⟨hx', (he x hx).2⟩, (he x hx).1, not_le.mpr (hx'.trans hsb.2)⟩
  have hlim : Continuous (fun ρ : ℝ ↦ (∫ x in D, g x) + volume.real D * ρ) := by fun_prop
  simpa using ge_of_tendsto ((hlim.continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) hn

/-- For a smooth compactly supported real function `u` on Euclidean space, let `V(s)`
and `A(s)` be the volume and the integral of `‖Du‖²` on the superlevel `{u ≥ s}`.
Suppose `0 < a < b` and for each `a < s < b`, adding the closed ball of radius `t`
to this superlevel increases its volume by at least `t P` for all sufficiently small
`t > 0`, with `P ≥ 0`. Then `2 q P (b-a) ≤ A(a)-A(b) + q² (V(a)-V(b))` for every `q ≥ 0`. -/
public theorem energy_strip {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) {a b P : ℝ} (ha : 0 < a) (hab : a < b) (hp : 0 ≤ P)
    (h : ∀ s ∈ Ioo a b, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      volume.real {z | s ≤ u z} + t * P ≤ volume.real ({z | s ≤ u z} + closedBall 0 t))
    {q : ℝ} (hq : 0 ≤ q) :
    2 * q * (P * (b - a)) ≤
      ((∫ x in {z | a ≤ u z}, ‖fderiv ℝ u x‖ ^ 2) - (∫ x in {z | b ≤ u z}, ‖fderiv ℝ u x‖ ^ 2)) +
        q ^ 2 * (volume.real {z | a ≤ u z} - volume.real {z | b ≤ u z}) := by
  let D := {z | a ≤ u z} \ {z | b ≤ u z}
  let g := fun x ↦ ‖fderiv ℝ u x‖
  have hK : IsCompact {z | a ≤ u z} :=
    hs.isCompact_preimage hu.continuous isClosed_Ici (not_le.mpr ha)
  have hD : volume D ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hK.measure_lt_top.ne
  have hg : Continuous g := (hu.continuous_fderiv (by simp)).norm
  have hi : IntegrableOn g D volume := (hg.continuousOn.integrableOn_compact hK).mono_set
    sdiff_subset
  have hi' : IntegrableOn (fun x ↦ g x ^ 2) {z | a ≤ u z} volume :=
    (hg.pow 2).continuousOn.integrableOn_compact hK
  have hi'' : IntegrableOn (fun _ ↦ q ^ 2) D volume := integrableOn_const hD
  have hsub : {z | b ≤ u z} ⊆ {z | a ≤ u z} := fun _ hx ↦ hab.le.trans hx
  have hm : MeasurableSet {z | b ≤ u z} :=
    measurableSet_le measurable_const hu.continuous.measurable
  refine (mul_le_mul_of_nonneg_left (strip_gradient hu hs ha hp h)
    (by positivity : 0 ≤ 2 * q)).trans ?_
  calc
    _ = ∫ x in D, 2 * q * g x := (integral_const_mul _ _).symm
    _ ≤ ∫ x in D, g x ^ 2 + q ^ 2 := integral_mono (hi.const_mul _)
      (Integrable.add (hi'.mono_set sdiff_subset) hi'')
      (fun x ↦ by dsimp; nlinarith [sq_nonneg (g x - q)])
    _ = _ := by
      rw [integral_add (hi'.mono_set sdiff_subset) hi'', setIntegral_const, smul_eq_mul,
        mul_comm _ (q ^ 2), measureReal_sdiff hsub hm hK.measure_lt_top.ne,
        setIntegral_sdiff hm hi' hsub]

end MathlibExt.Analysis.AsymmetricCapacity
