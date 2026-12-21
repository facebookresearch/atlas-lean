/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.Combinatorics.CanonicalLineInterlacing
import Mathlib

namespace MetaMathlibExt

open scoped BigOperators Topology
open Filter Polynomial Set

@[expose] public noncomputable section

/-!
# Symmetric basis polynomials on the canonical line

In positive dimension with `2 * j ≤ d`, the symmetric basis polynomials grow on the canonical
line. They have a root criterion away from the central index and nested CL-spans for `j > 0`.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Lemma 3.
-/

/-- **CL-span.** The CL-span of a complex polynomial $f$ is the convex hull, in $\mathbb{C}$
viewed as a real vector space, of the set of roots of $f$ lying on the canonical line, the line
of complex numbers with real part $-1/2$. Here the zero polynomial is regarded as having no
roots, so its CL-span is empty.

When nonempty, the CL-span is an interval of the canonical line.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Section 2 (definition of `clspan`).
-/
public def clspan (f : Polynomial ℂ) : Set ℂ :=
  convexHull ℝ {z | z ∈ f.roots ∧ z ∈ canonicalLine}

private lemma bBasis_normalized_limit (d j : ℕ) :
    Tendsto (fun t : ℝ =>
      (bBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) /
        (Complex.I ^ d * (t : ℂ) ^ d)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_inv_atTop_zero
  have hprod : Tendsto (fun t : ℝ => ∏ k ∈ Finset.range d,
      (1 + (((((d : ℤ) - j - k : ℤ) : ℂ) - 1 / 2) / Complex.I) *
        ((t⁻¹ : ℝ) : ℂ))) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range d) (fun k _ =>
      ((hinv.const_mul
        (((((d : ℤ) - j - k : ℤ) : ℂ) - 1 / 2) / Complex.I)).const_add 1))
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  simp only [bBasis, eval_prod, eval_add, eval_X, eval_C]
  have hdenom : Complex.I ^ d * (t : ℂ) ^ d =
      ∏ _k ∈ Finset.range d, (Complex.I * (t : ℂ)) := by simp [mul_pow]
  rw [hdenom, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k _
  push_cast
  field_simp [ht', Complex.I_ne_zero]
  ring

private lemma pBasis_growth (d j : ℕ) (hd : 0 < d) :
    Tendsto (fun t : ℝ =>
      ((pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) / Complex.I ^ d).re)
      atTop atTop := by
  have ht : Tendsto (fun t : ℝ => t ^ d) atTop atTop := tendsto_pow_atTop hd.ne'
  have hnormalize : ∃ c : ℝ, 0 < c ∧ Tendsto (fun t : ℝ =>
      ((pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) /
        (Complex.I ^ d * (t : ℂ) ^ d)).re) atTop (𝓝 c) := by
    by_cases h : 2 * j = d
    · refine ⟨1, by norm_num, ?_⟩
      simpa [pBasis, h, Function.comp_def] using
        Complex.continuous_re.tendsto 1 |>.comp (bBasis_normalized_limit d j)
    · refine ⟨2, by norm_num, ?_⟩
      have hsum := (bBasis_normalized_limit d j).add (bBasis_normalized_limit d (d - j))
      convert Complex.continuous_re.tendsto (1 + 1) |>.comp hsum using 1 <;>
        norm_num [pBasis, h, add_div, Function.comp_def]
  obtain ⟨c, hc, hlimit⟩ := hnormalize
  apply (hlimit.pos_mul_atTop hc ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht' : (t : ℂ) ^ d ≠ 0 := pow_ne_zero _ (by exact_mod_cast ne_of_gt ht)
  have heq (z : ℂ) : (z / (Complex.I ^ d * (t : ℂ) ^ d)).re * t ^ d =
      (z / Complex.I ^ d).re := by
    rw [div_mul_eq_div_div, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    field_simp
  exact heq _

private lemma bBasis_split (d j : ℕ) (hj : 2 * j ≤ d) (z : ℂ) :
    (bBasis d j).eval z =
      (∏ k ∈ Finset.range (d - 2 * j), (z + ((d - j : ℕ) : ℂ) - k)) *
        ∏ k ∈ Finset.range (2 * j), (z + (j : ℂ) - k) := by
  have hdim : d = (d - 2 * j) + 2 * j := by omega
  simp only [bBasis, eval_prod, eval_add, eval_X, eval_C]
  rw [show Finset.range d = Finset.range (d - 2 * j + 2 * j) by rw [← hdim],
    Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    push_cast [Nat.cast_sub (show j ≤ d by omega), Nat.cast_sub hj]
    ring
  · apply Finset.prod_congr rfl
    intro k _
    push_cast [Nat.cast_sub hj]
    ring

private lemma bBasis_reflected_split (d j : ℕ) (hj : 2 * j ≤ d) (z : ℂ) :
    (bBasis d (d - j)).eval z =
      (∏ k ∈ Finset.range (2 * j), (z + (j : ℂ) - k)) *
        ∏ k ∈ Finset.range (d - 2 * j), (z - (j : ℂ) - k) := by
  have hdim : d = 2 * j + (d - 2 * j) := by omega
  simp only [bBasis, eval_prod, eval_add, eval_X, eval_C]
  rw [show Finset.range d = Finset.range (2 * j + (d - 2 * j)) by rw [← hdim],
    Finset.prod_range_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    push_cast [Nat.cast_sub (show j ≤ d by omega), Nat.cast_sub hj]
    ring
  · apply Finset.prod_congr rfl
    intro k _
    push_cast [Nat.cast_sub (show j ≤ d by omega), Nat.cast_sub hj]
    ring

private lemma canonical_integer_factor_ne_zero (t : ℝ) (a : ℤ) :
    (t : ℂ) * Complex.I - 1 / 2 + (a : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr
  have ha : (2 : ℝ) * (a : ℝ) = 1 := by linarith
  have hi : (2 : ℤ) * a = 1 := by exact_mod_cast ha
  omega

private lemma common_product_ne_zero (j : ℕ) (t : ℝ) :
    (∏ k ∈ Finset.range (2 * j),
      ((t : ℂ) * Complex.I - 1 / 2 + (j : ℂ) - k)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  simpa [Int.cast_sub, sub_eq_add_neg, add_assoc] using
    canonical_integer_factor_ne_zero t ((j : ℤ) - k)

private lemma reflected_tail (d j : ℕ) (hj : 2 * j ≤ d) (t : ℝ) :
    (∏ k ∈ Finset.range (d - 2 * j),
      ((t : ℂ) * Complex.I - 1 / 2 - (j : ℂ) - k)) =
      (-1 : ℂ) ^ (d - 2 * j) * starRingEnd ℂ
        (∏ k ∈ Finset.range (d - 2 * j),
          ((t : ℂ) * Complex.I - 1 / 2 + ((d - j : ℕ) : ℂ) - k)) := by
  have hn : 0 < d - 2 * j ∨ d - 2 * j = 0 := by omega
  rcases hn with hn | hn
  · rw [← Finset.prod_range_reflect
      (fun k => (t : ℂ) * Complex.I - 1 / 2 + ((d - j : ℕ) : ℂ) - k)]
    rw [map_prod]
    have hconst : (-1 : ℂ) ^ (d - 2 * j) =
        ∏ _k ∈ Finset.range (d - 2 * j), (-1 : ℂ) := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hsub : (d - 2 * j - 1 - k : ℕ) = (d - 2 * j) - (1 + k) := by omega
    rw [hsub]
    push_cast [Nat.cast_sub (show 1 + k ≤ d - 2 * j by omega),
      Nat.cast_sub hj, Nat.cast_sub (show j ≤ d by omega)]
    simp only [map_sub, map_add, map_mul, map_natCast, Complex.conj_ofReal,
      Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  · simp [hn]

private lemma phase_line_criterion (n : ℕ) (a : ℂ) :
    a + (-1 : ℂ) ^ n * starRingEnd ℂ a = 0 ↔
      ∃ r : ℝ, a = (r : ℂ) * Complex.I ^ (n + 1) := by
  have hi : Complex.I ^ n ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hc : starRingEnd ℂ (Complex.I ^ n) = (-1 : ℂ) ^ n * Complex.I ^ n := by
    simp [map_pow, Complex.conj_I, ← mul_pow]
  have hm : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]
    simp
  constructor
  · intro h
    let b := a / Complex.I ^ n
    have ha : a = b * Complex.I ^ n := by simp [b, hi]
    have hb : b + starRingEnd ℂ b = 0 := by
      apply (mul_right_cancel₀ hi)
      calc
        (b + starRingEnd ℂ b) * Complex.I ^ n =
            a + (-1 : ℂ) ^ n * starRingEnd ℂ a := by
          rw [ha, map_mul, hc]
          linear_combination -(starRingEnd ℂ b * Complex.I ^ n) * hm
        _ = 0 * Complex.I ^ n := by rw [h, zero_mul]
    have hre : b.re = 0 := by
      have hr := congrArg Complex.re hb
      simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hr
      linarith
    refine ⟨b.im, ?_⟩
    have hb' : b = (b.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    calc
      a = b * Complex.I ^ n := ha
      _ = (b.im : ℂ) * Complex.I ^ (n + 1) := by
        conv_lhs => rw [hb']
        rw [pow_succ]
        ring
  · rintro ⟨r, rfl⟩
    rw [pow_succ, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, hc]
    linear_combination -((r : ℂ) * Complex.I ^ n * Complex.I) * hm

private lemma pBasis_root_criterion (d j : ℕ) (hj : 2 * j ≤ d)
    (hne : 2 * j ≠ d) (t : ℝ) :
    (pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) = 0 ↔
      ∃ r : ℝ, ∏ k ∈ Finset.range (d - 2 * j),
          ((t : ℂ) * Complex.I - 1 / 2 + ((d - j : ℕ) : ℂ) - (k : ℂ)) =
        (r : ℂ) * Complex.I ^ (d - 2 * j + 1) := by
  rw [pBasis, ite_eq_right hne, eval_add, bBasis_split d j hj,
    bBasis_reflected_split d j hj, reflected_tail d j hj]
  rw [mul_comm (∏ k ∈ Finset.range (d - 2 * j),
    ((t : ℂ) * Complex.I - 1 / 2 + ((d - j : ℕ) : ℂ) - k))
    (∏ k ∈ Finset.range (2 * j),
      ((t : ℂ) * Complex.I - 1 / 2 + (j : ℂ) - k)), ← mul_add, mul_eq_zero]
  simp only [common_product_ne_zero j t, false_or]
  exact phase_line_criterion _ _

private def tailFactor (d j k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) - (((d - j : ℕ) : ℝ) - k - 1 / 2 : ℝ) * Complex.I

private def tailPhase (d j : ℕ) (t : ℝ) : ℝ :=
  -(∑ k ∈ Finset.range (d - 2 * j), (tailFactor d j k t).arg)

private lemma tail_width_pos (d j k : ℕ) (hj : 2 * j ≤ d)
    (hk : k ∈ Finset.range (d - 2 * j)) :
    0 < ((d - j : ℕ) : ℝ) - k - 1 / 2 := by
  have hnat : k + j + 1 ≤ d - j := by have := Finset.mem_range.mp hk; omega
  have hreal : (k : ℝ) + j + 1 ≤ (d - j : ℕ) := by exact_mod_cast hnat
  have hj0 : (0 : ℝ) ≤ j := by positivity
  linarith

private lemma tailFactor_ne_zero (d j k : ℕ) (hj : 2 * j ≤ d)
    (hk : k ∈ Finset.range (d - 2 * j)) (t : ℝ) : tailFactor d j k t ≠ 0 := by
  have hw := tail_width_pos d j k hj hk
  intro h
  have := congrArg Complex.im h
  simp [tailFactor] at this
  linarith

private lemma tail_product_polar (d j : ℕ) (t : ℝ) :
    (∏ k ∈ Finset.range (d - 2 * j), tailFactor d j k t) =
      ((∏ k ∈ Finset.range (d - 2 * j), ‖tailFactor d j k t‖ : ℝ) : ℂ) *
        Complex.exp (-(tailPhase d j t : ℂ) * Complex.I) := by
  rw [tailPhase]
  push_cast
  rw [neg_neg, Finset.sum_mul, Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

private lemma tail_product_re_zero_iff (d j : ℕ) (hj : 2 * j ≤ d) (t : ℝ) :
    (∏ k ∈ Finset.range (d - 2 * j), tailFactor d j k t).re = 0 ↔
      Real.cos (tailPhase d j t) = 0 := by
  rw [tail_product_polar d j, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero,
    ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  exact mul_eq_zero.trans (or_iff_right
    (ne_of_gt (Finset.prod_pos fun k hk => norm_pos_iff.mpr
      (tailFactor_ne_zero d j k hj hk t))))

private lemma tail_product_normalized (d j : ℕ) (t : ℝ) :
    (∏ k ∈ Finset.range (d - 2 * j),
      ((t : ℂ) * Complex.I - 1 / 2 + ((d - j : ℕ) : ℂ) - k)) /
        Complex.I ^ (d - 2 * j) =
      ∏ k ∈ Finset.range (d - 2 * j), tailFactor d j k t := by
  have hconst : Complex.I ^ (d - 2 * j) =
      ∏ _k ∈ Finset.range (d - 2 * j), Complex.I := by simp
  rw [hconst, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro k _
  dsimp [tailFactor]
  push_cast
  apply (div_eq_iff Complex.I_ne_zero).mpr
  linear_combination (((d - j : ℕ) : ℂ) - k - 1 / 2) * Complex.I_sq

private lemma pBasis_root_phase (d j : ℕ) (hj : 2 * j ≤ d) (hne : 2 * j ≠ d)
    (t : ℝ) :
    (pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) = 0 ↔
      Real.cos (tailPhase d j t) = 0 := by
  rw [← tail_product_re_zero_iff d j hj, ← tail_product_normalized,
    pBasis_root_criterion d j hj hne]
  have hi : Complex.I ^ (d - 2 * j) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  constructor
  · rintro ⟨r, hr⟩
    have heq : (r : ℂ) * Complex.I ^ (d - 2 * j + 1) /
        Complex.I ^ (d - 2 * j) = (r : ℂ) * Complex.I := by
      rw [pow_succ]
      field_simp
    rw [hr, heq]
    simp
  · intro h
    let a := (∏ k ∈ Finset.range (d - 2 * j),
      ((t : ℂ) * Complex.I - 1 / 2 + ((d - j : ℕ) : ℂ) - k)) /
        Complex.I ^ (d - 2 * j)
    have ha : a = (a.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero] using h
      · simp
    refine ⟨a.im, ?_⟩
    calc
      _ = a * Complex.I ^ (d - 2 * j) := by simp [a, hi]
      _ = (a.im : ℂ) * Complex.I ^ (d - 2 * j + 1) := by
        conv_lhs => rw [ha]
        rw [pow_succ]
        ring

private lemma tailPhase_nonneg (d j : ℕ) (hj : 2 * j ≤ d) (t : ℝ) :
    0 ≤ tailPhase d j t := by
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro k hk
  apply le_of_lt
  apply Complex.arg_neg_iff.mpr
  have hw := tail_width_pos d j k hj hk
  simpa [tailFactor] using neg_neg_of_pos hw

private lemma tailPhase_ge_half_pi_of_root (d j : ℕ) (hj : 2 * j ≤ d)
    (hne : 2 * j ≠ d) (t : ℝ)
    (ht : (pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) = 0) :
    Real.pi / 2 ≤ tailPhase d j t := by
  have hc := (pBasis_root_phase d j hj hne t).mp ht
  have hn := tailPhase_nonneg d j hj t
  by_contra h
  have hp : 0 < Real.cos (tailPhase d j t) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], lt_of_not_ge h⟩
  rw [hc] at hp
  exact lt_irrefl _ hp

private lemma tailFactor_arg_limit (d j k : ℕ) :
    Tendsto (fun t : ℝ => (tailFactor d j k t).arg) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_inv_atTop_zero
  have hlimit : Tendsto (fun t : ℝ =>
      1 - (((d - j : ℕ) : ℝ) - k - 1 / 2 : ℝ) * Complex.I * ((t⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    simpa using (hinv.const_mul
      ((((d - j : ℕ) : ℝ) - k - 1 / 2 : ℝ) * Complex.I)).const_sub 1
  have harg := (Complex.continuousAt_arg (by
    simp [Complex.mem_slitPlane_iff] : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp hlimit
  have harg' : Tendsto (fun t : ℝ =>
      (1 - (((d - j : ℕ) : ℝ) - k - 1 / 2 : ℝ) * Complex.I *
        ((t⁻¹ : ℝ) : ℂ)).arg) atTop (𝓝 0) := by
    simpa [Function.comp_def] using harg
  apply harg'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have heq : tailFactor d j k t = (t : ℂ) *
      (1 - (((d - j : ℕ) : ℝ) - k - 1 / 2 : ℝ) * Complex.I * ((t⁻¹ : ℝ) : ℂ)) := by
    dsimp [tailFactor]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt ht)]
  rw [heq, Complex.arg_real_mul _ ht]

private lemma tailPhase_limit (d j : ℕ) :
    Tendsto (tailPhase d j) atTop (𝓝 0) := by
  change Tendsto (fun t : ℝ =>
    -(∑ k ∈ Finset.range (d - 2 * j), (tailFactor d j k t).arg)) atTop (𝓝 0)
  simpa using
    (tendsto_finsetSum (Finset.range (d - 2 * j)) fun k _ =>
      tailFactor_arg_limit d j k).neg

private lemma tailPhase_continuous (d j : ℕ) (hj : 2 * j ≤ d) :
    Continuous (tailPhase d j) := by
  apply Continuous.neg
  apply continuous_finsetSum
  intro k hk
  apply continuous_iff_continuousAt.mpr
  intro t
  have hw := tail_width_pos d j k hj hk
  refine (Complex.continuousAt_arg ?_).comp ?_
  · rw [Complex.mem_slitPlane_iff]
    right
    simpa [tailFactor] using ne_of_lt (neg_neg_of_pos hw)
  · fun_prop [tailFactor]

private lemma tailPhase_prev (d j : ℕ) (hj : 2 * j ≤ d) (hjpos : 0 < j) (t : ℝ) :
    tailPhase d j t ≤ tailPhase d (j - 1) t := by
  have hdim : d - 2 * (j - 1) = (d - 2 * j) + 2 := by omega
  have hfactor (k : ℕ) : tailFactor d (j - 1) (1 + k) t = tailFactor d j k t := by
    dsimp [tailFactor]
    have ha : (d - (j - 1) : ℕ) = (d - j) + 1 := by omega
    rw [ha]
    push_cast
    ring
  have hsum : (∑ k ∈ Finset.range (d - 2 * (j - 1)),
      (tailFactor d (j - 1) k t).arg) =
      (tailFactor d (j - 1) 0 t).arg +
        (∑ k ∈ Finset.range (d - 2 * j), (tailFactor d j k t).arg) +
          (tailFactor d (j - 1) (d - 2 * j + 1) t).arg := by
    rw [hdim, show d - 2 * j + 2 = (d - 2 * j + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp_rw [show ∀ k : ℕ, k + 1 = 1 + k from fun k => Nat.add_comm k 1, hfactor]
    ring
  have hnonpos (k : ℕ) (hk : k ∈ Finset.range (d - 2 * (j - 1))) :
      (tailFactor d (j - 1) k t).arg ≤ 0 := by
    apply le_of_lt
    apply Complex.arg_neg_iff.mpr
    have hw := tail_width_pos d (j - 1) k (by omega) hk
    simpa [tailFactor] using neg_neg_of_pos hw
  have hfirst := hnonpos 0 (by simp [hdim])
  have hlast := hnonpos (d - 2 * j + 1) (by simp [hdim])
  dsimp [tailPhase]
  rw [hsum]
  linarith

private lemma pBasis_ne_zero (d j : ℕ) : pBasis d j ≠ 0 := by
  have hm (k : ℕ) : (bBasis d k).Monic :=
    monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hdeg (k : ℕ) : (bBasis d k).natDegree = d := by
    unfold bBasis
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_id]
  have hc (k : ℕ) : (bBasis d k).coeff d = 1 := by
    simpa only [hdeg] using (hm k).coeff_natDegree
  by_cases h : 2 * j = d
  · simpa [pBasis, h] using (hm j).ne_zero
  · intro hz
    have hcoeff := congrArg (fun f : ℂ[X] => f.coeff d) hz
    simp only [pBasis, ite_eq_right h, coeff_add, hc, coeff_zero] at hcoeff
    norm_num at hcoeff

private lemma pBasis_conj_eval (d j : ℕ) (z : ℂ) :
    starRingEnd ℂ ((pBasis d j).eval z) = (pBasis d j).eval (starRingEnd ℂ z) := by
  have hb (k : ℕ) : starRingEnd ℂ ((bBasis d k).eval z) =
      (bBasis d k).eval (starRingEnd ℂ z) := by
    simp only [bBasis, eval_prod, eval_add, eval_X, map_prod, map_add,
      map_intCast, eval_intCast]
  unfold pBasis
  split_ifs <;> simp only [eval_add, map_add, hb]

private lemma pBasis_root_neg_height (d j : ℕ) (t : ℝ)
    (ht : (pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) = 0) :
    (pBasis d j).eval (((-t : ℝ) : ℂ) * Complex.I - 1 / 2) = 0 := by
  have h := congrArg (starRingEnd ℂ) ht
  simpa [pBasis_conj_eval, map_ofNat] using h

private lemma previous_root_above (d j : ℕ) (hj : 2 * j ≤ d) (hjpos : 0 < j)
    (hne : 2 * j ≠ d) (t : ℝ)
    (ht : (pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) = 0) :
    ∃ u : ℝ, t ≤ u ∧ (pBasis d (j - 1)).eval ((u : ℂ) * Complex.I - 1 / 2) = 0 := by
  have hp : Real.pi / 2 ≤ tailPhase d (j - 1) t :=
    (tailPhase_ge_half_pi_of_root d j hj hne t ht).trans
      (tailPhase_prev d j hj hjpos t)
  have hlimit := (tailPhase_limit d (j - 1)).eventually_lt_const
    (show 0 < Real.pi / 2 by positivity)
  obtain ⟨b, hb, htb⟩ := (hlimit.and (eventually_ge_atTop t)).exists
  obtain ⟨u, hu, hphase⟩ := intermediate_value_Icc' htb
    (tailPhase_continuous d (j - 1) (by omega)).continuousOn ⟨hb.le, hp⟩
  refine ⟨u, hu.1, (pBasis_root_phase d (j - 1) (by omega) (by omega) u).mpr ?_⟩
  rw [hphase, Real.cos_pi_div_two]

private lemma canonical_point_in_span (d j : ℕ) (u t : ℝ) (hu : |t| ≤ u)
    (hroot : (pBasis d j).eval ((u : ℂ) * Complex.I - 1 / 2) = 0) :
    (t : ℂ) * Complex.I - 1 / 2 ∈ clspan (pBasis d j) := by
  have hplus : (u : ℂ) * Complex.I - 1 / 2 ∈ clspan (pBasis d j) := by
    apply subset_convexHull ℝ _
    exact ⟨(mem_roots (pBasis_ne_zero d j)).mpr hroot, by simp [canonicalLine]⟩
  have hminus : ((-u : ℝ) : ℂ) * Complex.I - 1 / 2 ∈ clspan (pBasis d j) := by
    apply subset_convexHull ℝ _
    exact ⟨(mem_roots (pBasis_ne_zero d j)).mpr (pBasis_root_neg_height d j u hroot),
      by simp [canonicalLine]⟩
  have hu0 : 0 ≤ u := (abs_nonneg t).trans hu
  rcases eq_or_lt_of_le hu0 with hu0 | hu0
  · have ht0 : t = 0 := abs_eq_zero.mp (le_antisymm (hu.trans_eq hu0.symm) (abs_nonneg t))
    simpa [← hu0, ht0] using hplus
  · let a : ℝ := (t + u) / (2 * u)
    have ha0 : 0 ≤ a := div_nonneg (by linarith [neg_abs_le t]) (by positivity)
    have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [le_abs_self t])
    have hp (v : ℝ) : (v : ℂ) * Complex.I - 1 / 2 = ⟨-(1 / 2), v⟩ := by
      apply Complex.ext <;> norm_num
    have heq : (t : ℂ) * Complex.I - 1 / 2 =
        (1 - a) • (((-u : ℝ) : ℂ) * Complex.I - 1 / 2) +
          a • ((u : ℂ) * Complex.I - 1 / 2) := by
      simp_rw [hp]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul]
      · ring
      · dsimp [a]
        field_simp
        ring
    rw [heq]
    exact (convex_convexHull ℝ _ ) hminus hplus (by linarith) ha0 (by ring)

private lemma pBasis_span_subset (d j : ℕ) (hj : 2 * j ≤ d) (hjpos : 0 < j) :
    clspan (pBasis d j) ⊆ clspan (pBasis d (j - 1)) := by
  apply convexHull_min ?_ (convex_convexHull ℝ _)
  rintro z ⟨hzroot, hzline⟩
  have hzre : z.re = -(1 / 2 : ℝ) := hzline
  have hz : z = (z.im : ℂ) * Complex.I - 1 / 2 := by
    apply Complex.ext <;> simp [hzre]
  have heval : (pBasis d j).eval ((z.im : ℂ) * Complex.I - 1 / 2) = 0 := by
    have hroot := isRoot_of_mem_roots hzroot
    change (pBasis d j).eval z = 0 at hroot
    rwa [hz] at hroot
  by_cases h : 2 * j = d
  · have hnz : (bBasis d j).eval ((z.im : ℂ) * Complex.I - 1 / 2) ≠ 0 := by
      simp only [bBasis, eval_prod, eval_add, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun k _ =>
        canonical_integer_factor_ne_zero z.im ((d : ℤ) - j - k)
    exact False.elim (hnz (by simpa [pBasis, h] using heval))
  · have habs : (pBasis d j).eval (((|z.im| : ℝ) : ℂ) * Complex.I - 1 / 2) = 0 := by
      rcases le_total 0 z.im with ht | ht
      · simpa [abs_of_nonneg ht] using heval
      · simpa [abs_of_nonpos ht] using pBasis_root_neg_height d j z.im heval
    obtain ⟨u, hu, hroot⟩ := previous_root_above d j hj hjpos h |z.im| habs
    rw [hz]
    exact canonical_point_in_span d (j - 1) u z.im hu hroot

/-- **The symmetric basis polynomials on the canonical line.** Let $d \ge 1$ and $j$ be natural
numbers with $2j \le d$, let $p^d_j$ be the symmetric basis polynomial, and let $i$ be the
imaginary unit. Then:
(a) the real part of $p^d_j(it - \tfrac12) / i^d$ tends to $+\infty$ as the real number $t$
tends to $+\infty$;
(b) if $2j \ne d$, then for every real $t$ we have $p^d_j(it - \tfrac12) = 0$ if and only if
there is a real number $r$ with
$\prod_{k=0}^{d-2j-1} \bigl(it - \tfrac12 + (d - j) - k\bigr) = r \, i^{d-2j+1}$, that is,
the falling factorial $(it - \tfrac12 + d - j)_{d-2j}$ lies in $\mathbb{R} \, i^{d-2j+1}$;
(c) if $j \ge 1$, then the CL-span of $p^d_j$ is contained in the CL-span of $p^d_{j-1}$.

The values in (a) are real by Remark 1 of the paper. The paper also allows $d = 0$, where (a)
fails because $p^0_0 = 1$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Lemma 3.
-/
public theorem pBasis_canonicalLine_properties (d j : ℕ) (hd : 0 < d) (hj : 2 * j ≤ d) :
    Tendsto (fun t : ℝ =>
        ((pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) / Complex.I ^ d).re) atTop atTop ∧
    (2 * j ≠ d → ∀ t : ℝ, (pBasis d j).eval ((t : ℂ) * Complex.I - 1 / 2) = 0 ↔
      ∃ r : ℝ, ∏ i ∈ Finset.range (d - 2 * j),
          ((t : ℂ) * Complex.I - 1 / 2 + ((d - j : ℕ) : ℂ) - (i : ℂ)) =
        (r : ℂ) * Complex.I ^ (d - 2 * j + 1)) ∧
    (0 < j → clspan (pBasis d j) ⊆ clspan (pBasis d (j - 1)))
    := by
  exact ⟨pBasis_growth d j hd, pBasis_root_criterion d j hj, pBasis_span_subset d j hj⟩

end

end MetaMathlibExt
