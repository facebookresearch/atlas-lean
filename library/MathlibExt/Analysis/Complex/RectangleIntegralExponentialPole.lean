/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RectilinearCycle
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Rectangular contour integrals with a pole at one

A finite Taylor expansion of the exponential gives the residue polynomial without computing
individual derivatives of the regular factor. Its coefficients use a fixed rectangle.
-/

open Complex Set Filter Polynomial
open scoped Topology

namespace RectilinearRectangle

variable {b c : ℝ} {F G : ℂ → ℂ} {d : ℕ}

private lemma mem_box {l u : ℝ} (hbc : b ≤ c) (hlu : l ≤ u) (s : ℂ) :
    s ∈ (ofBounds b c l u).carrier ↔ s.re ∈ Icc b c ∧ s.im ∈ Icc l u := by
  simp only [carrier, Rectangle, mem_reProdIm, ofBounds_first_re, ofBounds_first_im,
    ofBounds_second_re, ofBounds_second_im, uIcc_of_le hbc, uIcc_of_le hlu]

private lemma height_eq (hb : b < 1) (hc : 1 < c)
    (hf : ∀ s : ℂ, s.re ∈ Icc b c → s ≠ 1 → DifferentiableAt ℂ F s)
    {Y : ℝ} (hY : 1 ≤ Y) :
    (ofBounds b c (-Y) Y).boundaryIntegral F = (ofBounds b c (-1) 1).boundaryIntegral F := by
  have hbc := (hb.trans hc).le
  have hvert (a : ℝ) (ha : a ∈ Icc b c) (ha1 : a ≠ 1) :
      Continuous fun y : ℝ => F (a + y * I) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hd := hf (a + y * I) (by simpa using ha) (fun e => ha1 (by simpa using congrArg re e))
    exact hd.continuousAt.comp (f := fun y : ℝ => (a : ℂ) + y * I) (by fun_prop)
  have h₀ := hvert b ⟨le_rfl, hbc⟩ hb.ne
  have h₁ := hvert c ⟨hbc, le_rfl⟩ hc.ne'
  have htop : (ofBounds b c 1 Y).boundaryIntegral F = 0 := by
    apply boundaryIntegral_eq_zero
    intro s hs
    obtain ⟨hr, hi, _⟩ := (mem_box hbc hY s).mp hs
    exact (hf s hr (by rintro rfl; norm_num at hi)).differentiableWithinAt
  have hbot : (ofBounds b c (-Y) (-1)).boundaryIntegral F = 0 := by
    apply boundaryIntegral_eq_zero
    intro s hs
    obtain ⟨hr, _, hi⟩ := (mem_box hbc (neg_le_neg hY) s).mp hs
    exact (hf s hr (by rintro rfl; norm_num at hi)).differentiableWithinAt
  rw [boundaryIntegral_ofBounds_horizontal_concat F b c (-Y) (-1) Y h₀ h₁,
    boundaryIntegral_ofBounds_horizontal_concat F b c (-1) 1 Y h₀ h₁, htop, hbot,
    add_zero, zero_add]

private lemma edge_sum {q : ℂ → ℂ} {p : ℕ → ℂ → ℂ} {a : ℕ → ℂ}
    {S : Set ℂ} {γ : ℝ → ℂ} {x y : ℝ} (hγ : Continuous γ)
    (hm : ∀ t ∈ uIcc x y, γ t ∈ S ∧ γ t ≠ 1)
    (hq : ContinuousOn q S) (hp : ∀ j, ∀ s ∈ S, s ≠ 1 → ContinuousAt (p j) s)
    (he : ∀ s ∈ S, s ≠ 1 → F s = q s + ∑ j ∈ Finset.range d, a j * p j s) :
    (∫ t in x..y, F (γ t)) = (∫ t in x..y, q (γ t)) +
      ∑ j ∈ Finset.range d, a j * ∫ t in x..y, p j (γ t) := by
  have hi (j : ℕ) (_ : j ∈ Finset.range d) :
      IntervalIntegrable (fun t => a j * p j (γ t)) MeasureTheory.volume x y := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (continuousAt_const.mul ((hp j _ (hm t ht).1 (hm t ht).2).comp
      hγ.continuousAt)).continuousWithinAt
  have hq' : IntervalIntegrable (fun t => q (γ t)) MeasureTheory.volume x y :=
    (hq.comp hγ.continuousOn fun t ht => (hm t ht).1).intervalIntegrable
  rw [intervalIntegral.integral_congr (g := fun t => q (γ t) +
    ∑ j ∈ Finset.range d, a j * p j (γ t)) (fun t ht => he _ (hm t ht).1 (hm t ht).2),
    intervalIntegral.integral_add hq' (by
      convert IntervalIntegrable.sum _ hi using 1
      funext t
      rw [Finset.sum_apply]),
    intervalIntegral.integral_finsetSum hi]
  simp_rw [intervalIntegral.integral_const_mul]

private lemma boundary_sum (hb : b < 1) (hc : 1 < c)
    {q : ℂ → ℂ} {p : ℕ → ℂ → ℂ} {a : ℕ → ℂ}
    (hq : DifferentiableOn ℂ q (ofBounds b c (-1) 1).carrier)
    (hp : ∀ j, ∀ s ∈ (ofBounds b c (-1) 1).carrier, s ≠ 1 → ContinuousAt (p j) s)
    (he : ∀ s ∈ (ofBounds b c (-1) 1).carrier, s ≠ 1 →
      F s = q s + ∑ j ∈ Finset.range d, a j * p j s) :
    (ofBounds b c (-1) 1).boundaryIntegral F =
      ∑ j ∈ Finset.range d, a j * (ofBounds b c (-1) 1).boundaryIntegral (p j) := by
  have hbc := (hb.trans hc).le
  have h11 : (-1 : ℝ) ≤ 1 := by norm_num
  have hh (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) (hy0 : y ≠ 0) :=
    edge_sum (γ := fun x : ℝ => (x : ℂ) + y * I) (x := b) (y := c) (by fun_prop)
      (fun t ht => ⟨by
        rw [uIcc_of_le hbc] at ht
        rw [mem_box hbc h11]
        simpa using And.intro ht hy, fun e => hy0 (by simpa using congrArg im e)⟩)
      hq.continuousOn hp he
  have hv (x : ℝ) (hx : x ∈ Icc b c) (hx1 : x ≠ 1) :=
    edge_sum (γ := fun y : ℝ => (x : ℂ) + y * I) (x := -1) (y := 1) (by fun_prop)
      (fun t ht => ⟨by
        rw [uIcc_of_le h11] at ht
        rw [mem_box hbc h11]
        simpa using And.intro hx ht, fun e => hx1 (by simpa using congrArg re e)⟩)
      hq.continuousOn hp he
  have hz := boundaryIntegral_eq_zero _ hq
  simp only [boundaryIntegral, ofBounds_first_re, ofBounds_first_im, ofBounds_second_re,
    ofBounds_second_im, smul_eq_mul] at hz ⊢
  rw [hh _ ⟨le_rfl, h11⟩ (by norm_num), hh _ ⟨h11, le_rfl⟩ one_ne_zero,
    hv _ ⟨hbc, le_rfl⟩ hc.ne', hv _ ⟨le_rfl, hbc⟩ hb.ne]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm _ I, ← Finset.mul_sum]
  linear_combination hz

private lemma exp_remainder (hb : b < 1) (hc : 1 < c) (d : ℕ) (v : ℝ) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ofBounds b c (-1) 1).carrier ∧
      ∀ s : ℂ, s ≠ 1 → q s =
        (exp ((s - 1) * v) - ∑ j ∈ Finset.range d, ((s - 1) * v) ^ j / j.factorial) /
          (s - 1) ^ d := by
  let S := (ofBounds b c (-1) 1).carrier
  have he : S = Icc b c ×ℂ Icc (-1) 1 := by
    ext s
    exact mem_box (hb.trans hc).le (by norm_num) s
  have hmem : S ∈ 𝓝 (1 : ℂ) := by
    rw [he]
    exact inter_mem (continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds hb hc))
      (continuous_im.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by simp) (by simp)))
  let R (s : ℂ) := (exp ((s - 1) * v) -
    ∑ j ∈ Finset.range d, ((s - 1) * v) ^ j / j.factorial) / (s - 1) ^ d
  have hd : DifferentiableOn ℂ R (S \ {1}) := by
    intro s hs
    have hn : (s - 1) ^ d ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs.2)
    apply DifferentiableAt.differentiableWithinAt
    dsimp only [R]
    fun_prop (disch := assumption)
  have hs : IsCompact S := he.symm ▸ isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn
    (f := fun s : ℂ => (s - 1) * v) (by fun_prop)
  have hbd : BddAbove ((norm ∘ R) '' (S \ {1})) := by
    refine ⟨‖(v : ℂ)‖ ^ d * Real.exp B, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    dsimp only [Function.comp_apply, R]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero _ (sub_ne_zero.mpr hs.2)))]
    refine (norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
    rw [norm_mul, mul_pow, norm_pow]
    have ht := Real.exp_le_exp.mpr (hB s hs.1)
    rw [norm_mul] at ht
    calc
      _ ≤ ‖s - 1‖ ^ d * ‖(v : ℂ)‖ ^ d * Real.exp B :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  exact ⟨_, differentiableOn_update_limUnder_of_bddAbove hmem hd hbd,
    fun s h => Function.update_of_ne h _ _⟩

/-- Suppose `b < 1 < c`, `G` is holomorphic at each point of the closed strip from `b` to `c`,
and `F(s) = G(s) / (s - 1)^d` off `1`. The real part of the integral of `F(s) exp(sv)` around
`[b,c] × [-Y,Y]`, divided by `2πi`, is `exp(v) P(v)` for one real polynomial `P` independent
of the real parameter `v` and the height `Y ≥ 1`. -/
public theorem exists_polynomial_boundaryIntegral_exp (hb : b < 1) (hc : 1 < c)
    (hg : ∀ s : ℂ, s.re ∈ Icc b c → DifferentiableAt ℂ G s)
    (he : ∀ s : ℂ, s ≠ 1 → F s = G s / (s - 1) ^ d) :
    ∃ P : ℝ[X], ∀ v Y : ℝ, 1 ≤ Y →
      (((ofBounds b c (-Y) Y).boundaryIntegral (fun s => F s * exp (s * v))) /
        (2 * Real.pi * I)).re = Real.exp v * P.eval v := by
  let R := ofBounds b c (-1) 1
  let p (j : ℕ) (s : ℂ) := F s * (s - 1) ^ j / j.factorial
  let a (j : ℕ) := (R.boundaryIntegral (p j) / (2 * Real.pi * I)).re
  refine ⟨∑ j ∈ Finset.range d, C (a j) * X ^ j, fun v Y hY => ?_⟩
  have hf (s : ℂ) (hs : s.re ∈ Icc b c) (hne : s ≠ 1) : DifferentiableAt ℂ F s := by
    have hp : DifferentiableAt ℂ (fun z : ℂ => (z - 1) ^ d) s := by fun_prop
    have h := (hg s hs).div hp (pow_ne_zero _ (sub_ne_zero.mpr hne))
    exact h.congr_of_eventuallyEq (by
      filter_upwards [compl_singleton_mem_nhds hne] with z hz using he z hz)
  rw [height_eq (F := fun s => F s * exp (s * v)) hb hc
    (fun s hs h => (hf s hs h).mul (by fun_prop)) hY]
  obtain ⟨q, hq, hq'⟩ := exp_remainder hb hc d v
  have hstrip (s : ℂ) (hs : s ∈ R.carrier) : s.re ∈ Icc b c :=
    ((mem_box (hb.trans hc).le (by norm_num) s).mp hs).1
  have hreg : DifferentiableOn ℂ (fun s => (Real.exp v : ℂ) * G s * q s) R.carrier :=
    fun s hs => (((hg s (hstrip s hs)).const_mul (Real.exp v : ℂ)).differentiableWithinAt).mul
      (hq s hs)
  have hp (j : ℕ) (s : ℂ) (hs : s ∈ R.carrier) (h : s ≠ 1) : ContinuousAt (p j) s := by
    have := (hf s (hstrip s hs) h).continuousAt
    exact (this.mul ((continuousAt_id.sub continuousAt_const).pow _)).div_const _
  have hsplit (s : ℂ) (_ : s ∈ R.carrier) (h : s ≠ 1) :
      F s * exp (s * v) = (Real.exp v : ℂ) * G s * q s +
        ∑ j ∈ Finset.range d, ((Real.exp v * v ^ j : ℝ) : ℂ) * p j s := by
    rw [show s * v = (v : ℂ) + (s - 1) * v by ring, exp_add, hq' s h]
    have hsum : (∑ j ∈ Finset.range d, ((Real.exp v * v ^ j : ℝ) : ℂ) * p j s) =
        (Real.exp v : ℂ) * F s * ∑ j ∈ Finset.range d, ((s - 1) * v) ^ j / j.factorial := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [p, mul_pow, ofReal_mul, ofReal_pow]
      ring
    rw [hsum, he s h, ofReal_exp]
    ring
  rw [boundary_sum hb hc hreg hp hsplit, Finset.sum_div, re_sum, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc, re_ofReal_mul, eval_mul, eval_C, eval_pow, eval_X]
  dsimp [a, R]
  ring

end RectilinearRectangle
