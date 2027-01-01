/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Hardy inequality for the Chebyshev weight

Complete the square on compact subintervals. At each end, the energy on the omitted
interval controls the boundary term by Cauchy–Schwarz. The estimates thus persist when
the compact subintervals increase to the whole open interval.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Polynomial.Chebyshev

local notation "w" => fun x : ℝ ↦ (Real.sqrt (1 - x ^ 2))⁻¹

private lemma radicand_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]

private lemma weight_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) * w x ^ 2 = 1 := by
  rw [inv_pow, Real.sq_sqrt (radicand_pos hx).le, mul_inv_cancel₀ (radicand_pos hx).ne']

private lemma weight_deriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt w (x * w x ^ 3) x := by
  have h := ((hasDerivAt_id x).pow 2).const_sub 1
  have hs := Real.sqrt_pos.2 (radicand_pos hx)
  convert (h.sqrt (radicand_pos hx).ne').inv hs.ne' using 1
  · rfl
  · simp [id]
    ring

private noncomputable abbrev mass (u : ℝ → ℝ) (x : ℝ) := u x ^ 2 * (1 + x ^ 2) * w x ^ 5
private noncomputable abbrev energy (u : ℝ → ℝ) (x : ℝ) := deriv u x ^ 2 * w x
private noncomputable abbrev flux (u : ℝ → ℝ) (x : ℝ) := u x ^ 2 * (x * w x ^ 3)

-- The product rule and the completed square; no differentiability of the weak
-- derivative is needed. This identity is used only where the representative is differentiable.
private lemma square_identity {u : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hu : DifferentiableAt ℝ u x) :
    (deriv u x + x * w x ^ 2 * u x) ^ 2 * w x - deriv (flux u) x = energy u x - mass u x := by
  have hd := (hu.hasDerivAt.pow 2).mul ((hasDerivAt_id x).mul ((weight_deriv hx).pow 3))
  rw [show deriv (flux u) x = _ from hd.deriv]
  dsimp [energy, mass]
  linear_combination (u x ^ 2 * w x ^ 3) * weight_sq hx

private lemma weight_smooth : ContDiffOn ℝ 1 w (Ioo (-1 : ℝ) 1) := by
  apply ContDiffOn.inv
  · exact (contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun x hx ↦ (radicand_pos hx).ne'
  · exact fun x hx ↦ (Real.sqrt_pos.2 (radicand_pos hx)).ne'

private lemma interior_estimate {u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsub : uIcc a b ⊆ Ioo (-1 : ℝ) 1) (hu : AbsolutelyContinuousOnInterval u a b)
    (he : IntervalIntegrable (energy u) volume a b) :
    IntervalIntegrable (mass u) volume a b ∧
      (∫ x in a..b, mass u x) ≤ (∫ x in a..b, energy u x) + (flux u b - flux u a) := by
  have hw := weight_smooth.mono hsub
  have hm : IntervalIntegrable (mass u) volume a b :=
    (((hu.continuousOn.pow 2).mul (continuousOn_const.add (continuousOn_id.pow 2))).mul
      (hw.continuousOn.pow 5)).intervalIntegrable
  have hf : AbsolutelyContinuousOnInterval (flux u) a b := by
    apply ((hu.mul hu).mul (contDiffOn_id.mul (hw.pow 3)).absolutelyContinuousOnInterval).congr
    intro x _
    simp [flux, pow_two]
  refine ⟨hm, ?_⟩
  rw [← hf.integral_deriv_eq_sub, ← intervalIntegral.integral_add he hf.intervalIntegrable_deriv]
  apply intervalIntegral.integral_mono_ae_restrict hab hm (he.add hf.intervalIntegrable_deriv)
  apply (ae_restrict_iff' measurableSet_Icc).2
  filter_upwards [hu.ae_differentiableAt] with x hd hx
  have hxu : x ∈ uIcc a b := uIcc_of_le hab ▸ hx
  have hn : 0 ≤ w x := inv_nonneg.2 (Real.sqrt_nonneg _)
  linarith only [square_identity (hsub hxu) (hd hxu),
    mul_nonneg (sq_nonneg (deriv u x + x * w x ^ 2 * u x)) hn]

-- Cauchy–Schwarz on an end interval, with a constant lower bound for its weight.
private lemma increment_bound {u : ℝ → ℝ} {a b k : ℝ} (hab : a < b) (hk : 0 ≤ k)
    (hw : ∀ x ∈ Ioo a b, k ≤ w x) (hu : AbsolutelyContinuousOnInterval u a b)
    (he : IntervalIntegrable (energy u) volume a b) :
    k * (u b - u a) ^ 2 ≤ (b - a) * ∫ x in a..b, energy u x := by
  let c := (u b - u a) / (b - a)
  have hi := ((hu.intervalIntegrable_deriv.const_mul (2 * c)).sub
    (intervalIntegrable_const (c := c ^ 2))).const_mul k
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le hi he fun x hx ↦ calc
    k * (2 * c * deriv u x - c ^ 2) ≤ k * deriv u x ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hk
      nlinarith [sq_nonneg (deriv u x - c)]
    _ ≤ energy u x := by simpa only [energy, mul_comm k] using
        mul_le_mul_of_nonneg_left (hw x hx) (sq_nonneg (deriv u x))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (hu.intervalIntegrable_deriv.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hu.integral_deriv_eq_sub,
    intervalIntegral.integral_const, smul_eq_mul] at h
  calc
    k * (u b - u a) ^ 2 = (b - a) * (k * (2 * c * (u b - u a) - (b - a) * c ^ 2)) := by
      dsimp [c]
      field_simp [sub_ne_zero.mpr hab.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab.le)

private lemma weight_mono_sq {r x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hrx : r ^ 2 ≤ x ^ 2) :
    w r ≤ w x :=
  inv_anti₀ (Real.sqrt_pos.2 (radicand_pos hx)) (Real.sqrt_le_sqrt (sub_le_sub_left hrx 1))

-- Multiplying the increment bound by the remaining weight costs at most one:
-- the coefficient is r/(1+r). In particular the flux vanishes with the tail energy.
private lemma flux_bound {r v e : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e)
    (h : w r * v ^ 2 ≤ (1 - r) * e) : v ^ 2 * (r * w r ^ 3) ≤ e := by
  have hw := weight_sq (x := r) ⟨by linarith, hr'⟩
  have hc : r * w r ^ 2 * (1 - r) ≤ 1 := by
    nlinarith only [hw, mul_nonneg (sq_nonneg (w r)) (sub_nonneg.mpr hr'.le)]
  calc
    v ^ 2 * (r * w r ^ 3) = (r * w r ^ 2) * (w r * v ^ 2) := by ring
    _ ≤ (r * w r ^ 2) * ((1 - r) * e) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ e := by rw [← mul_assoc]; exact mul_le_of_le_one_left he hc

private lemma tail_bounds {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (hl : u (-1) = 0) (hh : u 1 = 0) (he : IntervalIntegrable (energy u) volume (-1) 1)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    -flux u (-r) ≤ (∫ x in (-1)..(-r), energy u x) ∧ flux u r ≤ ∫ x in r..1, energy u x := by
  have hleft : uIcc (-1) (-r) ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hright : uIcc r 1 ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hr'.le, uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hE (x : ℝ) : 0 ≤ energy u x := by unfold energy; positivity
  constructor
  · have hi := increment_bound (k := w r) (by linarith : (-1 : ℝ) < -r) (by positivity)
      (fun x hx ↦ weight_mono_sq ⟨hx.1, by linarith [hx.2]⟩ (by nlinarith [hx.2]))
      (hu.mono hleft) (he.mono_set hleft)
    rw [hl, sub_zero, show -r - -1 = 1 - r by ring] at hi
    simpa [flux, neg_sq] using flux_bound hr hr'
      (intervalIntegral.integral_nonneg_of_forall (by linarith) hE) hi
  · have hi := increment_bound (k := w r) hr' (by positivity)
      (fun x hx ↦ weight_mono_sq ⟨by linarith [hx.1], hx.2⟩ (by nlinarith [hx.1]))
      (hu.mono hright) (he.mono_set hright)
    rw [hh, zero_sub, neg_sq] at hi
    exact flux_bound hr hr' (intervalIntegral.integral_nonneg_of_forall hr'.le hE) hi

private lemma flux_limits {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (hl : u (-1) = 0) (hh : u 1 = 0) (he : IntervalIntegrable (energy u) volume (-1) 1) :
    Tendsto (fun r ↦ -flux u (-r)) (𝓝[<] 1) (𝓝 0) ∧ Tendsto (flux u) (𝓝[<] 1) (𝓝 0) := by
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have ht : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hmem (r : ℝ) (h : r ∈ Ioo 0 1) : r ∈ uIcc (-1 : ℝ) 1 ∧ -r ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]
    exact ⟨⟨by linarith [h.1], h.2.le⟩, ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  have hL := (intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff').1 he)
    _ left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨ht.neg, hr.mono fun r h ↦ (hmem r h).2⟩)
  have hR := (intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').1 he)
    _ right_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨ht, hr.mono fun r h ↦ (hmem r h).1⟩)
  have hb := hr.mono fun r h ↦ tail_bounds hu hl hh he h.1.le h.2
  constructor
  · refine squeeze_zero' (hr.mono fun r h ↦ ?_) (hb.mono fun _ h ↦ h.1) ?_
    · simp only [flux, mul_neg, neg_mul, neg_neg]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg h.1.le (by positivity))
    · simpa only [Function.comp_def, intervalIntegral.integral_same] using hL
  · refine squeeze_zero' (hr.mono fun r h ↦ ?_) (hb.mono fun _ h ↦ h.2) ?_
    · exact mul_nonneg (sq_nonneg _) (mul_nonneg h.1.le (by positivity))
    · simpa only [Function.comp_def, intervalIntegral.integral_same] using hR

/-- **Hardy-type inequality for the Chebyshev weight.** Put $\omega(x)=(1-x^2)^{-1/2}$.
Let $u$ be absolutely continuous on $[-1,1]$, vanish at both endpoints, and satisfy
$\int_{-1}^1 (u')^2\omega\,dx<\infty$. Then $u^2(1+x^2)\omega^5$ is integrable and
$\int_{-1}^1 u^2(1+x^2)\omega^5\,dx\leq\int_{-1}^1 (u')^2\omega\,dx$.
This uses the absolutely continuous representative of the zero-trace weighted Sobolev function.

Source: [J. Shen and T. Tang, *Spectral and High-Order Methods with Applications*
(§3.7, Lemma 3.7.1, p. 134) (not read; unverified)][shenTang2006spectral]. -/
public theorem hardy_inequality {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u (-1) 1)
    (hl : u (-1) = 0) (hh : u 1 = 0)
    (he : IntervalIntegrable (fun x ↦ deriv u x ^ 2 * w x) volume (-1) 1) :
    IntervalIntegrable (fun x ↦ u x ^ 2 * (1 + x ^ 2) * w x ^ 5) volume (-1) 1 ∧
      (∫ x in (-1)..1, u x ^ 2 * (1 + x ^ 2) * w x ^ 5) ≤ ∫ x in (-1)..1, deriv u x ^ 2 * w x := by
  let r (n : ℕ) : ℝ := 1 - 1 / (n + 1 : ℝ)
  have hr (n : ℕ) : r n ∈ Ico 0 1 := by
    constructor
    · apply sub_nonneg.mpr ((div_le_one (by positivity)).2 ?_)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · exact sub_lt_self _ (by positivity)
  have ht : Tendsto r atTop (𝓝 1) := by
    simpa [r] using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlt : Tendsto r atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n ↦ (hr n).2⟩
  let E := ∫ x in (-1)..1, energy u x
  let S (n : ℕ) := Ioc (-r n) (r n)
  have hsub (n : ℕ) : S n ⊆ Ioc (-1 : ℝ) 1 := Ioc_subset_Ioc (by linarith [(hr n).2]) (hr n).2.le
  have hseg (n : ℕ) : IntegrableOn (mass u) (S n) ∧
      (∫ x in S n, mass u x) ≤ E + (flux u (r n) - flux u (-r n)) := by
    have hle : -r n ≤ r n := by linarith [(hr n).1]
    have hs : uIcc (-r n) (r n) ⊆ Ioo (-1 : ℝ) 1 := by
      rw [uIcc_of_le hle]
      exact Icc_subset_Ioo (by linarith [(hr n).2]) (hr n).2
    have hc : uIcc (-r n) (r n) ⊆ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact hs.trans Ioo_subset_Icc_self
    obtain ⟨hm, h⟩ := interior_estimate hle hs (hu.mono hc) (he.mono_set hc)
    refine ⟨hm.1, ?_⟩
    rw [← intervalIntegral.integral_of_le hle]
    have hn (x : ℝ) : 0 ≤ energy u x := mul_nonneg (sq_nonneg _) (by positivity)
    exact h.trans (add_le_add_left (intervalIntegral.integral_mono_interval
      (by linarith [(hr n).2]) hle (hr n).2.le (.of_forall hn) he) _)
  have hb := flux_limits hu hl hh he
  have hlim : Tendsto (fun n ↦ E + (flux u (r n) - flux u (-r n))) atTop (𝓝 E) := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (tendsto_const_nhds (x := E)).add ((hb.2.comp hlt).add (hb.1.comp hlt))
  have hcover : AECover (volume.restrict (Ioc (-1 : ℝ) 1)) atTop S := aecover_Ioc_of_Ioc ht.neg ht
  have hbound (n : ℕ) : (∫ x in S n, mass u x ∂volume.restrict (Ioc (-1 : ℝ) 1)) ≤
      E + (flux u (r n) - flux u (-r n)) := by
    rw [Measure.restrict_restrict_of_subset (hsub n)]
    exact (hseg n).2
  have hm : IntegrableOn (mass u) (Ioc (-1 : ℝ) 1) :=
    hcover.integrable_of_integral_bounded_of_nonneg_ae (E + 1) (fun n ↦ (hseg n).1.restrict)
      (.of_forall fun x ↦ by unfold mass; positivity)
      ((hlim.eventually_lt_const (lt_add_one E)).mono fun n h ↦ (hbound n).trans h.le)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hm, ?_⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact le_of_tendsto_of_tendsto' (hcover.integral_tendsto_of_countably_generated hm) hlim hbound

end Polynomial.Chebyshev
