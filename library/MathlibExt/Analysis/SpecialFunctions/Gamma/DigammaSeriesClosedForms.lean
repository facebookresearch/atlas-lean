/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.CatalanConstant
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import MathlibExt.Analysis.SpecialFunctions.Log.AlternatingHarmonic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.ZetaValues
import MathlibExt.NumberTheory.Harmonic.OddHarmonic

/-!
# Closed forms for a weighted digamma series

The sum of the differences of digamma values at successive odd quarters, weighted
by the inverse squares of odd integers, has an explicit value for each natural shift.

Adapted from a prior formalization of Abdulhafeez A. Abdulsalam's paper
*New closed forms for a class of digamma series and integrals*
(arXiv:2308.04362v2, Theorem 1, p. 7),
`FormalizedPapers/Analysis/Abdulsalam2023/DigammaSeries/ThetaOne.lean`.
The producer of the supplied legacy Lean material is unknown.
-/

public noncomputable section

namespace Complex

open scoped BigOperators Topology
open Filter Finset

private def closedValue (n : ℕ) : ℝ :=
  if n = 0 then
    -4 + (1 - Real.catalanConstant) * Real.pi + Real.pi ^ 2 / 4 * Real.log 2 +
      7 / 4 * (riemannZeta 3).re
  else if n = 1 then
    5 / 3 - (1 - Real.catalanConstant) * Real.pi + (1 - Real.log 2) * Real.pi ^ 2 / 4 -
      7 / 4 * (riemannZeta 3).re
  else if n = 2 then
    -14 / 5 + (1 - Real.catalanConstant) * Real.pi +
      (Real.log 2 - 1 / 2) * Real.pi ^ 2 / 4 + 7 / 4 * (riemannZeta 3).re
  else if Odd n then
    3 - 1 / 8 * (∑ j ∈ Icc 1 ((n - 1) / 2),
        (4 * (j : ℝ) + 1) * ((harmonic (2 * j - 1) : ℝ) -
          2 * (harmonic (4 * j - 1) : ℝ)) / ((j : ℝ) ^ 2 * (2 * (j : ℝ) + 1) ^ 2))
      - (∑ j ∈ Icc 1 ((n - 1) / 2),
        1 / ((2 * (j : ℝ) + 1) ^ 2 * (4 * (j : ℝ) + 1)))
      + 4 * (∑ j ∈ Icc 1 n, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1))
      - (1 - Real.catalanConstant) * Real.pi
      + (1 - Real.log 2 - 1 / 2 *
        ∑ j ∈ Icc 1 ((n - 1) / 2), 1 / ((j : ℝ) * (2 * (j : ℝ) + 1))) *
        Real.pi ^ 2 / 4 - 7 / 4 * (riemannZeta 3).re
  else
    -10 / 3 - 1 / 8 * (∑ j ∈ Icc 1 ((n - 2) / 2),
        (3 + 4 * (j : ℝ)) * ((harmonic (2 * j - 1) : ℝ) -
          2 * (harmonic (4 * j - 1) : ℝ)) /
          (((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) + 1) ^ 2))
      - (∑ j ∈ Icc 1 ((n - 2) / 2),
        (4 * (j : ℝ) ^ 3 + (j : ℝ) ^ 2 - 4 * (j : ℝ) - 2) /
          (((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) + 1) ^ 2 *
            (4 * (j : ℝ) + 3) * (4 * (j : ℝ) + 1)))
      - 4 * (∑ j ∈ Icc 1 n, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1))
      + (1 - Real.catalanConstant) * Real.pi
      + (Real.log 2 - 1 / 2 - 1 / 2 *
        ∑ j ∈ Icc 1 ((n - 2) / 2), 1 / (((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) *
        Real.pi ^ 2 / 4 + 7 / 4 * (riemannZeta 3).re

private noncomputable def oddRecip (k : ℕ) : ℝ := 1 / (2 * (k : ℝ) + 1)

private noncomputable def altOdd (k : ℕ) : ℝ := (-1 : ℝ) ^ k * oddRecip k

private noncomputable def altOddSq (k : ℕ) : ℝ := (-1 : ℝ) ^ k * oddRecip k ^ 2

private noncomputable def partialOdd (n : ℕ) : ℝ := ∑ k ∈ range n, altOdd k

private lemma oddRecip_pos (k : ℕ) : 0 < oddRecip k := by
  unfold oddRecip
  positivity

private lemma oddRecip_le_one (k : ℕ) : oddRecip k ≤ 1 := by
  unfold oddRecip
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma oddRecip_antitone : Antitone oddRecip := by
  intro m n h
  unfold oddRecip
  gcongr

private lemma abs_altOdd (k : ℕ) : |altOdd k| = oddRecip k := by
  simp [altOdd, abs_mul, abs_pow, abs_of_pos (oddRecip_pos k)]

private lemma abs_altOddSq (k : ℕ) : |altOddSq k| = oddRecip k ^ 2 := by
  simp [altOddSq, abs_mul, abs_pow, abs_of_pos (oddRecip_pos k)]

private lemma alternating_partial_bounds (n : ℕ) (f : ℕ → ℝ)
    (hf : Antitone f) (hp : ∀ k, 0 ≤ f k) :
    0 ≤ ∑ k ∈ range n, (-1 : ℝ) ^ k * f k ∧
      (∑ k ∈ range n, (-1 : ℝ) ^ k * f k) ≤ f 0 := by
  induction n generalizing f with
  | zero => simpa using hp 0
  | succ n ih =>
    have h := ih (fun k => f (k + 1)) (fun _ _ h => hf (Nat.add_le_add_right h 1))
      (fun k => hp (k + 1))
    rw [sum_range_succ']
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib]
    have hf01 := hf (show 0 ≤ 1 by omega)
    constructor <;> linarith [h.1, h.2]

private lemma partialOdd_bounds (n : ℕ) : 0 ≤ partialOdd n ∧ partialOdd n ≤ 1 := by
  simpa [partialOdd, altOdd, oddRecip] using
    alternating_partial_bounds n oddRecip oddRecip_antitone (fun k => (oddRecip_pos k).le)

private lemma norm_partialOdd (n : ℕ) : ‖partialOdd n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (partialOdd_bounds n).1]
  exact (partialOdd_bounds n).2

private lemma partialOdd_limit : Tendsto partialOdd atTop (𝓝 (Real.pi / 4)) := by
  unfold partialOdd
  simpa [partialOdd, altOdd, oddRecip, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four

private lemma summable_oddRecip_sq : Summable (fun k => oddRecip k ^ 2) := by
  have h : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  apply h.of_nonneg_of_le (fun k => sq_nonneg _)
  intro k
  simp only [oddRecip, div_pow, one_pow]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma summable_altOddSq : Summable altOddSq := by
  convert Real.summable_catalanConstant_terms using 1
  funext k
  simp [altOddSq, oddRecip, div_eq_mul_inv]

private lemma altOddSq_sum : ∑' k, altOddSq k = Real.catalanConstant := by
  rw [Real.catalanConstant_eq_tsum]
  congr 1
  funext k
  simp [altOddSq, oddRecip, div_eq_mul_inv]

private lemma summable_weight_partial (f : ℕ → ℕ) :
    Summable (fun k => altOddSq k * partialOdd (f k)) := by
  apply summable_oddRecip_sq.of_norm_bounded
  intro k
  rw [norm_mul, Real.norm_eq_abs, abs_altOddSq]
  simpa using mul_le_mul_of_nonneg_left (norm_partialOdd (f k)) (sq_nonneg (oddRecip k))

private lemma tendsto_weighted_partial (f : ℕ → ℕ → ℕ) (g : ℕ → ℝ)
    (hf : ∀ k, Tendsto (fun n => partialOdd (f n k)) atTop (𝓝 (g k))) :
    Tendsto (fun n => ∑' k, altOddSq k * partialOdd (f n k)) atTop
      (𝓝 (∑' k, altOddSq k * g k)) := by
  apply tendsto_tsum_of_dominated_convergence summable_oddRecip_sq
  · intro k
    exact tendsto_const_nhds.mul (hf k)
  · exact Eventually.of_forall (fun n k => by
      rw [norm_mul, Real.norm_eq_abs, abs_altOddSq]
      simpa using mul_le_mul_of_nonneg_left (norm_partialOdd (f n k))
        (sq_nonneg (oddRecip k)))

private lemma partialOdd_zero : partialOdd 0 = 0 := by
  simp [partialOdd]

private lemma partialOdd_succ (n : ℕ) : partialOdd (n + 1) = partialOdd n + altOdd n := by
  exact sum_range_succ _ _

private lemma partialOdd_add (m n : ℕ) :
    partialOdd (m + n) = partialOdd m + ∑ k ∈ range n, altOdd (k + m) := by
  simpa only [partialOdd, Nat.add_comm] using sum_range_add altOdd m n

private lemma oddRecip_limit : Tendsto oddRecip atTop (𝓝 0) := by
  unfold oddRecip
  simp only [one_div]
  apply Tendsto.inv_tendsto_atTop
  apply tendsto_atTop_add_const_right
  exact tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two

private lemma negative_harmonic_limit :
    Tendsto (fun n => ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) atTop
      (𝓝 (-Real.log 2)) := by
  simpa only [pow_succ, mul_neg_one, neg_div, sum_neg_distrib] using
    Real.tendsto_sum_alternating_harmonic.neg

private lemma finite_convolution (a b : ℕ → ℝ) (N : ℕ) :
    (∑ m ∈ range N, ∑ j ∈ range (m + 1), b j * a (m - j)) =
      ∑ j ∈ range N, b j * ∑ k ∈ range (N - j), a k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, sum_range_succ]
    simp only [Nat.sub_self, Nat.add_sub_cancel_left, sum_range_one]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    have h : N + 1 - j = (N - j) + 1 := by have := mem_range.mp hj; omega
    rw [h, sum_range_succ]
    ring

private lemma convolution_limit :
    Tendsto (fun N => ∑ m ∈ range N,
        ∑ j ∈ range (m + 1), altOddSq j * altOdd (m - j)) atTop
      (𝓝 (Real.catalanConstant * (Real.pi / 4))) := by
  have ht := tendsto_weighted_partial (fun N k => N - k) (fun _ => Real.pi / 4)
    (fun k => partialOdd_limit.comp (tendsto_sub_atTop_nat k))
  rw [tsum_mul_right, altOddSq_sum] at ht
  apply ht.congr
  intro N
  rw [finite_convolution]
  change (∑' k, altOddSq k * partialOdd (N - k)) =
    ∑ k ∈ range N, altOddSq k * partialOdd (N - k)
  apply tsum_eq_sum
  intro k hk
  have h : N - k = 0 := by have := not_lt.mp (mt mem_range.mpr hk); omega
  rw [h, partialOdd_zero, mul_zero]

private lemma oddRecip_sq_sum : ∑' k, oddRecip k ^ 2 = Real.pi ^ 2 / 8 := by
  have hs := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 24) := by
    convert hs.mul_left (1 / 4) using 1
    · funext k
      push_cast
      ring
    · ring
  have ho := summable_oddRecip_sq.hasSum
  have ho' : HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
      (∑' k, oddRecip k ^ 2) := by
    convert ho using 1
    funext k
    simp [oddRecip]
  have hall := he.even_add_odd (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) ho'
  have hv := hall.unique hs
  linarith

private lemma summable_oddRecip_cube : Summable (fun k => oddRecip k ^ 3) := by
  apply summable_oddRecip_sq.of_nonneg_of_le (fun k => pow_nonneg (oddRecip_pos k).le _)
  intro k
  calc oddRecip k ^ 3 = oddRecip k ^ 2 * oddRecip k := by ring
    _ ≤ oddRecip k ^ 2 * 1 := mul_le_mul_of_nonneg_left (oddRecip_le_one k) (sq_nonneg _)
    _ = oddRecip k ^ 2 := mul_one _

private lemma oddRecip_cube_sum : ∑' k, oddRecip k ^ 3 = 7 / 8 * (riemannZeta 3).re := by
  have hz : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hzv : ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 3 = (riemannZeta 3).re := by
    have hzeta : riemannZeta 3 = Complex.ofReal (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 3) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
        zeta_nat_eq_tsum_of_gt_one (by norm_num), Complex.ofReal_tsum]
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
    simpa only [Complex.ofReal_re] using (congrArg Complex.re hzeta).symm
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 3) ((riemannZeta 3).re / 8) := by
    convert (hz.hasSum.mul_left (1 / 8)) using 1
    · funext k
      push_cast
      ring
    · rw [hzv]; ring
  have ho := summable_oddRecip_cube.hasSum
  have ho' : HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 3)
      (∑' k, oddRecip k ^ 3) := by
    convert ho using 1
    funext k
    simp [oddRecip]
  have hall := he.even_add_odd (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 3) ho'
  have hv := hall.tsum_eq
  rw [hzv] at hv
  linarith

private lemma negOne_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  simp

private lemma odd_partial_fraction (m j : ℕ) (h : j ≤ m) :
    1 / (2 * (j : ℝ) + 1) ^ 2 / (2 * ((m - j : ℕ) : ℝ) + 1) =
      (1 / (2 * (j : ℝ) + 1) + 1 / (2 * ((m - j : ℕ) : ℝ) + 1)) /
        (4 * ((m : ℝ) + 1) ^ 2) +
      (1 / (2 * (j : ℝ) + 1) ^ 2) / (2 * ((m : ℝ) + 1)) := by
  rw [Nat.cast_sub h]
  have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * ((m : ℝ) - (j : ℝ)) + 1) ≠ 0 := by
    have : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith
  have h3 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma convolution_term (m : ℕ) :
    (∑ j ∈ range (m + 1), altOddSq j * altOdd (m - j)) =
      (-1 : ℝ) ^ m *
        ((∑ j ∈ range (m + 1), oddRecip j) / (2 * ((m : ℝ) + 1) ^ 2) +
          (∑ j ∈ range (m + 1), oddRecip j ^ 2) / (2 * ((m : ℝ) + 1))) := by
  have ht (j : ℕ) (hj : j ∈ range (m + 1)) :
      altOddSq j * altOdd (m - j) = (-1 : ℝ) ^ m *
        ((oddRecip j + oddRecip (m - j)) / (4 * ((m : ℝ) + 1) ^ 2) +
          oddRecip j ^ 2 / (2 * ((m : ℝ) + 1))) := by
    have h : j ≤ m := by have := mem_range.mp hj; omega
    unfold altOddSq altOdd
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le h]
    congr 1
    simpa [oddRecip, div_pow, div_eq_mul_inv, mul_assoc] using odd_partial_fraction m j h
  rw [sum_congr rfl ht, ← mul_sum, sum_add_distrib, ← sum_div, ← sum_div,
    sum_add_distrib]
  have hr : (∑ j ∈ range (m + 1), oddRecip (m - j)) =
      ∑ j ∈ range (m + 1), oddRecip j := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect oddRecip (m + 1)
  rw [hr]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma triangular_exchange (f : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range N, ∑ j ∈ range k, f k j) =
      ∑ j ∈ range N, ∑ k ∈ range (N - j - 1), f (j + k + 1) j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [Nat.add_sub_cancel_left, Nat.sub_self, sum_range_zero, add_zero]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hjN : j < N := mem_range.mp hj
    have h1 : N + 1 - j - 1 = (N - j - 1) + 1 := by omega
    have h2 : j + (N - j - 1) + 1 = N := by omega
    rw [h1, sum_range_succ, h2]

private noncomputable def diagonalValue : ℝ := ∑' k, altOddSq k * partialOdd (k + 1)

private noncomputable def squareTail (j N : ℕ) : ℝ :=
  ∑ k ∈ range N, altOddSq (j + k + 1)

private noncomputable def fullSquareTail (j : ℕ) : ℝ := ∑' k : ℕ, altOddSq (j + k + 1)

private lemma squareTail_norm (j N : ℕ) : ‖squareTail j N‖ ≤ oddRecip j ^ 2 := by
  have hanti : Antitone (fun k => oddRecip (j + k + 1) ^ 2) := by
    intro m n h
    exact pow_le_pow_left₀ (oddRecip_pos _).le (oddRecip_antitone (by omega)) 2
  have hp (k : ℕ) : 0 ≤ oddRecip (j + k + 1) ^ 2 := sq_nonneg _
  have hh := alternating_partial_bounds N _ hanti hp
  have he : squareTail j N = (-1 : ℝ) ^ (j + 1) *
      ∑ k ∈ range N, (-1 : ℝ) ^ k * oddRecip (j + k + 1) ^ 2 := by
    simp only [squareTail, altOddSq, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [he, norm_mul]
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg hh.1]
  apply hh.2.trans
  exact pow_le_pow_left₀ (oddRecip_pos _).le (oddRecip_antitone (by omega)) 2

private lemma squareTail_limit (j : ℕ) :
    Tendsto (squareTail j) atTop (𝓝 (fullSquareTail j)) := by
  have hs : Summable (fun k => altOddSq (j + k + 1)) := by
    apply summable_altOddSq.comp_injective
    intro a b h
    dsimp at h
    omega
  exact hs.hasSum.tendsto_sum_nat

private lemma summable_a_squareTail (f : ℕ → ℕ) :
    Summable (fun j => altOdd j * squareTail j (f j)) := by
  apply summable_oddRecip_cube.of_norm_bounded
  intro j
  rw [norm_mul, Real.norm_eq_abs, abs_altOdd]
  calc oddRecip j * ‖squareTail j (f j)‖ ≤ oddRecip j * oddRecip j ^ 2 :=
      mul_le_mul_of_nonneg_left (squareTail_norm j (f j)) (oddRecip_pos j).le
    _ = oddRecip j ^ 3 := by ring

private lemma a_squareTail_limit (f : ℕ → ℕ → ℕ)
    (hf : ∀ j, Tendsto (fun N => f N j) atTop atTop) :
    Tendsto (fun N => ∑' j, altOdd j * squareTail j (f N j)) atTop
      (𝓝 (∑' j, altOdd j * fullSquareTail j)) := by
  apply tendsto_tsum_of_dominated_convergence summable_oddRecip_cube
  · intro j
    exact tendsto_const_nhds.mul ((squareTail_limit j).comp (hf j))
  · exact Eventually.of_forall (fun N j => by
      rw [norm_mul, Real.norm_eq_abs, abs_altOdd]
      calc oddRecip j * ‖squareTail j (f N j)‖ ≤ oddRecip j * oddRecip j ^ 2 :=
          mul_le_mul_of_nonneg_left (squareTail_norm j (f N j)) (oddRecip_pos j).le
        _ = oddRecip j ^ 3 := by ring)

private lemma a_fullSquareTail_sum :
    (∑' j, altOdd j * fullSquareTail j) = diagonalValue - 7 / 8 * (riemannZeta 3).re := by
  have ht := a_squareTail_limit (fun N j => N - j - 1)
    (fun j => (tendsto_sub_atTop_nat 1).comp (tendsto_sub_atTop_nat j))
  have he (N : ℕ) :
      (∑' j, altOdd j * squareTail j (N - j - 1)) =
        ∑ k ∈ range N, altOddSq k * partialOdd k := by
    rw [tsum_eq_sum (s := range N)]
    · unfold squareTail partialOdd
      simp only [mul_sum]
      rw [triangular_exchange]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    · intro j hj
      have h : N - j - 1 = 0 := by have := not_lt.mp (mt mem_range.mpr hj); omega
      simp [h, squareTail]
  have ht' : Tendsto (fun N => ∑ k ∈ range N, altOddSq k * partialOdd k) atTop
      (𝓝 (∑' k, altOddSq k * partialOdd k)) :=
    (summable_weight_partial id).hasSum.tendsto_sum_nat
  have hv := tendsto_nhds_unique (ht.congr he) ht'
  rw [hv]
  have hid (k : ℕ) : altOddSq k * partialOdd (k + 1) =
      altOddSq k * partialOdd k + oddRecip k ^ 3 := by
    rw [partialOdd_succ, mul_add]
    congr 1
    unfold altOddSq altOdd
    calc (-1 : ℝ) ^ k * oddRecip k ^ 2 * ((-1 : ℝ) ^ k * oddRecip k) =
        ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * oddRecip k ^ 3 := by ring
      _ = oddRecip k ^ 3 := by rw [negOne_mul_self, one_mul]
  unfold diagonalValue
  simp_rw [hid]
  have hh : Summable (fun k => altOddSq k * partialOdd k) := summable_weight_partial id
  rw [Summable.tsum_add hh summable_oddRecip_cube,
    oddRecip_cube_sum]
  ring

private noncomputable def shiftedDifference (m j : ℕ) : ℝ :=
  oddRecip j ^ 2 * oddRecip (j + m) - oddRecip (j + m) ^ 2 * oddRecip j

private lemma summable_oddRecip_shift_sq (m : ℕ) : Summable (fun j => oddRecip (j + m) ^ 2) := by
  exact (summable_nat_add_iff m).mpr summable_oddRecip_sq

private lemma summable_shiftedDifference (m : ℕ) : Summable (shiftedDifference m) := by
  apply Summable.sub
  · apply summable_oddRecip_sq.of_norm_bounded
    intro j
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_pos (oddRecip_pos _)]
    simpa using mul_le_mul_of_nonneg_left (oddRecip_le_one (j + m)) (sq_nonneg (oddRecip j))
  · apply (summable_oddRecip_shift_sq m).of_norm_bounded
    intro j
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_pos (oddRecip_pos _)]
    simpa using mul_le_mul_of_nonneg_left (oddRecip_le_one j) (sq_nonneg (oddRecip (j + m)))

private lemma shiftedDifference_fraction (m j : ℕ) (hm : 0 < m) :
    shiftedDifference m j =
      (oddRecip j ^ 2 + oddRecip (j + m) ^ 2) / (2 * (m : ℝ)) -
        (oddRecip j - oddRecip (j + m)) / (2 * (m : ℝ) ^ 2) := by
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * ((j : ℝ) + (m : ℝ)) + 1 ≠ 0 := by positivity
  unfold shiftedDifference oddRecip
  push_cast
  field_simp
  ring

private lemma shiftedOdd_limit (m : ℕ) :
    Tendsto (fun N => ∑ j ∈ range N, (oddRecip j - oddRecip (j + m))) atTop
      (𝓝 (∑ j ∈ range m, oddRecip j)) := by
  have hh : Tendsto (fun N => ∑ j ∈ range m, oddRecip (N + j)) atTop (𝓝 0) := by
    convert tendsto_finsetSum (range m) (fun j _ => oddRecip_limit.comp (tendsto_add_atTop_nat j))
      using 1 <;> simp
  have he (N : ℕ) : (∑ j ∈ range N, (oddRecip j - oddRecip (j + m))) =
      (∑ j ∈ range m, oddRecip j) - ∑ j ∈ range m, oddRecip (N + j) := by
    have h := sum_range_add oddRecip N m
    have h' := sum_range_add oddRecip m N
    rw [Nat.add_comm N m] at h
    rw [h'] at h
    simp only [sum_sub_distrib]
    simp only [Nat.add_comm m] at h
    linarith
  simpa only [sub_zero] using (tendsto_const_nhds.sub hh).congr (fun N => (he N).symm)

private lemma shiftedDifference_sum (m : ℕ) (hm : 0 < m) :
    (∑' j, shiftedDifference m j) =
      (2 * (Real.pi ^ 2 / 8) - ∑ j ∈ range m, oddRecip j ^ 2) / (2 * (m : ℝ)) -
        (∑ j ∈ range m, oddRecip j) / (2 * (m : ℝ) ^ 2) := by
  have hsq := summable_oddRecip_sq.sum_add_tsum_nat_add m
  rw [oddRecip_sq_sum] at hsq
  have ht := ((summable_oddRecip_sq.hasSum.tendsto_sum_nat.add
    (summable_oddRecip_shift_sq m).hasSum.tendsto_sum_nat).div_const (2 * (m : ℝ))).sub
    ((shiftedOdd_limit m).div_const (2 * (m : ℝ) ^ 2))
  have he (N : ℕ) :
      ((∑ j ∈ range N, oddRecip j ^ 2) + ∑ j ∈ range N, oddRecip (j + m) ^ 2) /
          (2 * (m : ℝ)) -
        (∑ j ∈ range N, (oddRecip j - oddRecip (j + m))) / (2 * (m : ℝ) ^ 2) =
          ∑ j ∈ range N, shiftedDifference m j := by
    simp only [sum_congr rfl (fun j _ => shiftedDifference_fraction m j hm),
      sum_sub_distrib, ← sum_div, ← sum_add_distrib]
  have hv := tendsto_nhds_unique ((summable_shiftedDifference m).hasSum.tendsto_sum_nat)
    (ht.congr he)
  rw [hv, oddRecip_sq_sum]
  have hs : (∑' j, oddRecip (j + m) ^ 2) = Real.pi ^ 2 / 8 - ∑ j ∈ range m, oddRecip j ^ 2 :=
    eq_sub_of_add_eq' hsq
  rw [hs]
  ring

private lemma negOne_add_mul (j m : ℕ) :
    (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + m) = (-1 : ℝ) ^ m := by
  rw [pow_add, ← mul_assoc, negOne_mul_self, one_mul]

private lemma signed_shiftedDifference (m j : ℕ) :
    (-1 : ℝ) ^ (m + 1) * shiftedDifference (m + 1) j =
      altOddSq j * altOdd (j + m + 1) - altOdd j * altOddSq (j + m + 1) := by
  unfold shiftedDifference altOddSq altOdd
  rw [← Nat.add_assoc]
  have h1 := negOne_add_mul j (m + 1)
  calc
    _ = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + m + 1)) *
        (oddRecip j ^ 2 * oddRecip (j + m + 1) -
          oddRecip (j + m + 1) ^ 2 * oddRecip j) := by
      rw [← Nat.add_assoc] at h1
      rw [h1]
    _ = _ := by ring

private noncomputable def differencePartial (N : ℕ) : ℝ :=
  ∑ m ∈ range N, (-1 : ℝ) ^ (m + 1) * ∑' j, shiftedDifference (m + 1) j

private lemma differencePartial_decomposition (N : ℕ) :
    differencePartial N =
      (∑' j, altOddSq j * partialOdd (j + N + 1)) - diagonalValue -
        ∑' j, altOdd j * squareTail j N := by
  unfold differencePartial
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun m _ =>
    (summable_shiftedDifference (m + 1)).mul_left ((-1 : ℝ) ^ (m + 1)))]
  have he (j : ℕ) :
      (∑ m ∈ range N, (-1 : ℝ) ^ (m + 1) * shiftedDifference (m + 1) j) =
        (altOddSq j * partialOdd (j + N + 1) - altOddSq j * partialOdd (j + 1)) -
          altOdd j * squareTail j N := by
    simp_rw [signed_shiftedDifference, sum_sub_distrib, ← mul_sum]
    have hp := partialOdd_add (j + 1) N
    have hx : (∑ m ∈ range N, altOdd (j + m + 1)) =
        partialOdd (j + N + 1) - partialOdd (j + 1) := by
      have hp' : partialOdd (j + N + 1) = partialOdd (j + 1) +
          ∑ m ∈ range N, altOdd (j + m + 1) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp
      exact eq_sub_of_add_eq' hp'.symm
    rw [hx]
    change altOddSq j * (partialOdd (j + N + 1) - partialOdd (j + 1)) -
      altOdd j * squareTail j N = _
    ring
  simp_rw [he]
  rw [Summable.tsum_sub ((summable_weight_partial (fun j => j + N + 1)).sub
      (summable_weight_partial (fun j => j + 1))) (summable_a_squareTail (fun _ => N)),
    Summable.tsum_sub (summable_weight_partial (fun j => j + N + 1))
      (summable_weight_partial (fun j => j + 1))]
  rfl

private lemma differencePartial_limit_one :
    Tendsto differencePartial atTop
      (𝓝 (Real.catalanConstant * (Real.pi / 4) - 2 * diagonalValue + 7 / 8 * (riemannZeta 3).re)) := by
  have ht := tendsto_weighted_partial (fun N j => j + N + 1) (fun _ => Real.pi / 4)
    (fun j => partialOdd_limit.comp (by
      simpa only [Nat.add_assoc, Nat.add_comm j] using
        tendsto_add_atTop_nat (j + 1)))
  rw [tsum_mul_right, altOddSq_sum] at ht
  have hu := a_squareTail_limit (fun N _ => N) (fun _ => tendsto_id)
  rw [a_fullSquareTail_sum] at hu
  have h := (ht.sub_const diagonalValue).sub hu
  convert h.congr (fun N => (differencePartial_decomposition N).symm) using 1
  congr 1
  ring

private lemma differencePartial_formula (N : ℕ) :
    differencePartial N =
      Real.pi ^ 2 / 8 * (∑ m ∈ range N, (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) +
        ∑ m ∈ range N, ∑ j ∈ range (m + 1), altOddSq j * altOdd (m - j) := by
  unfold differencePartial
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [shiftedDifference_sum (m + 1) (by omega), convolution_term]
  simp only [Nat.cast_add, Nat.cast_one, pow_succ, mul_neg_one]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma differencePartial_limit_two :
    Tendsto differencePartial atTop
      (𝓝 (-Real.pi ^ 2 / 8 * Real.log 2 + Real.catalanConstant * (Real.pi / 4))) := by
  have h := (negative_harmonic_limit.const_mul (Real.pi ^ 2 / 8)).add convolution_limit
  convert h.congr (fun N => (differencePartial_formula N).symm) using 1
  congr 1
  ring

private lemma diagonalValue_evaluation :
    diagonalValue = Real.pi ^ 2 / 16 * Real.log 2 + 7 / 16 * (riemannZeta 3).re := by
  have h := tendsto_nhds_unique differencePartial_limit_one differencePartial_limit_two
  linarith

private noncomputable def digammaDifference (k : ℕ) : ℂ :=
  Complex.digamma ((2 * (k : ℂ) + 5) / 4) - Complex.digamma ((2 * (k : ℂ) + 3) / 4)

private lemma quarter_not_integer (n : ℤ) : (1 / 4 : ℂ) ≠ (n : ℂ) := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh
  have hz : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by constructor <;> linarith
  have hi : (0 : ℤ) < n ∧ n < 1 := by exact_mod_cast hz
  omega

/-- The digamma value at $3/4$ exceeds that at $1/4$ by $\pi$. -/
public lemma digamma_quarter_difference :
    Complex.digamma (3 / 4) - Complex.digamma (1 / 4) = (Real.pi : ℂ) := by
  have h := Complex.digamma_one_sub quarter_not_integer
  have hc : Complex.cot ((Real.pi : ℂ) * (1 / 4)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cot]
    have hr : Real.cot (Real.pi / 4) = 1 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
        div_self (by positivity)]
    rw [hr, Complex.ofReal_one]
  norm_num only [show (1 : ℂ) - 1 / 4 = 3 / 4 by norm_num, hc, mul_one] at h
  linear_combination h

private lemma positive_real_not_neg_nat {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro he
  have hh := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.natCast_re] at hh
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

private lemma digammaDifference_zero : digammaDifference 0 = ((4 - Real.pi : ℝ) : ℂ) := by
  have h := Complex.digamma_apply_add_one (1 / 4)
    (positive_real_not_neg_nat (by norm_num : 0 < (1 / 4 : ℂ).re))
  have hd := digamma_quarter_difference
  unfold digammaDifference
  norm_num at h ⊢
  linear_combination h - hd

private lemma digammaDifference_recurrence (k : ℕ) :
    digammaDifference (k + 1) + digammaDifference k = ((4 * oddRecip (k + 1) : ℝ) : ℂ) := by
  have h := Complex.digamma_apply_add_one ((2 * (k : ℂ) + 3) / 4)
    (positive_real_not_neg_nat (by
      have he : ((2 * (k : ℂ) + 3) / 4).re = (2 * (k : ℝ) + 3) / 4 := by
        norm_num [Complex.div_re, Complex.normSq, Complex.mul_re, Complex.mul_im]
      rw [he]
      positivity))
  unfold digammaDifference
  push_cast
  rw [show (2 * ((k : ℂ) + 1) + 5) / 4 = (2 * (k : ℂ) + 3) / 4 + 1 by ring,
    show (2 * ((k : ℂ) + 1) + 3) / 4 = (2 * (k : ℂ) + 5) / 4 by ring, h]
  simp only [sub_add_sub_cancel]
  unfold oddRecip
  push_cast
  rw [inv_div]
  ring

private lemma digammaDifference_formula (k : ℕ) :
    digammaDifference k =
      (((-1 : ℝ) ^ k * (4 * partialOdd (k + 1) - Real.pi) : ℝ) : ℂ) := by
  induction k with
  | zero =>
    rw [digammaDifference_zero]
    simp [partialOdd, altOdd, oddRecip]
  | succ k ih =>
    have h := digammaDifference_recurrence k
    rw [ih] at h
    rw [partialOdd_succ (k + 1), altOdd, pow_succ]
    push_cast at h ⊢
    have hn' : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination h - 4 * (oddRecip (k + 1) : ℂ) * hn'

private noncomputable def realDifference (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (4 * partialOdd (k + 1) - Real.pi)

private lemma realDifference_norm (k : ℕ) : ‖realDifference k‖ ≤ 4 + Real.pi := by
  unfold realDifference
  rw [norm_mul]
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Real.norm_eq_abs (4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 4),
    Real.norm_eq_abs Real.pi, abs_of_pos Real.pi_pos]
  linarith [norm_partialOdd (k + 1)]

private lemma summable_realDifference (n : ℕ) :
    Summable (fun k => realDifference (k + n) * oddRecip k ^ 2) := by
  apply (summable_oddRecip_sq.mul_left (4 + Real.pi)).of_norm_bounded
  intro k
  rw [norm_mul, Real.norm_eq_abs (oddRecip k ^ 2), abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (realDifference_norm (k + n)) (sq_nonneg _)

private lemma realDifference_recurrence (k : ℕ) :
    realDifference (k + 1) + realDifference k = 4 * oddRecip (k + 1) := by
  have h := digammaDifference_recurrence k
  simp only [digammaDifference_formula] at h
  apply Complex.ofReal_injective
  simpa only [realDifference, Complex.ofReal_add] using h

private noncomputable def thetaValue (n : ℕ) : ℝ :=
  ∑' k : ℕ, realDifference (k + 1 + n) * oddRecip (k + 1) ^ 2

private lemma summable_thetaValue (n : ℕ) :
    Summable (fun k : ℕ => realDifference (k + 1 + n) * oddRecip (k + 1) ^ 2) := by
  exact (summable_nat_add_iff 1).mpr (summable_realDifference n)

private lemma thetaValue_zero :
    thetaValue 0 = -4 + (1 - Real.catalanConstant) * Real.pi +
      Real.pi ^ 2 / 4 * Real.log 2 + 7 / 4 * (riemannZeta 3).re := by
  have he (k : ℕ) : realDifference k * oddRecip k ^ 2 =
      4 * (altOddSq k * partialOdd (k + 1)) - Real.pi * altOddSq k := by
    unfold realDifference altOddSq
    ring
  have hs := (summable_realDifference 0).tsum_eq_zero_add
  simp only [Nat.add_zero] at hs
  change (∑' k, realDifference k * oddRecip k ^ 2) =
    realDifference 0 * oddRecip 0 ^ 2 + thetaValue 0 at hs
  simp only [he] at hs
  rw [Summable.tsum_sub ((summable_weight_partial (fun k => k + 1)).mul_left 4)
      (summable_altOddSq.mul_left Real.pi), tsum_mul_left, tsum_mul_left, altOddSq_sum] at hs
  change 4 * diagonalValue - Real.pi * Real.catalanConstant = _ at hs
  rw [diagonalValue_evaluation] at hs
  norm_num [altOddSq, partialOdd, altOdd, oddRecip] at hs
  linarith

private lemma oddHarmonic_cast_eq_sum (m : ℕ) :
    (MetaMathlibExt.oddHarmonic m : ℝ) = ∑ j ∈ range m, oddRecip j := by
  unfold MetaMathlibExt.oddHarmonic oddRecip
  push_cast
  rfl

private lemma oddHarmonic_succ (m : ℕ) :
    (MetaMathlibExt.oddHarmonic (m + 1) : ℝ) =
      (MetaMathlibExt.oddHarmonic m : ℝ) + oddRecip m := by
  rw [MetaMathlibExt.oddHarmonic_succ]
  push_cast
  rfl

private lemma summable_reciprocal_product (m : ℕ) :
    Summable (fun k => oddRecip k ^ 2 * oddRecip (k + m)) := by
  apply summable_oddRecip_sq.of_norm_bounded
  intro k
  rw [norm_mul, Real.norm_eq_abs (oddRecip k ^ 2), abs_of_nonneg (sq_nonneg _),
    Real.norm_eq_abs, abs_of_pos (oddRecip_pos _)]
  simpa using mul_le_mul_of_nonneg_left (oddRecip_le_one (k + m)) (sq_nonneg (oddRecip k))

private lemma reciprocal_product_fraction (m k : ℕ) (hm : 0 < m) :
    oddRecip k ^ 2 * oddRecip (k + m) = oddRecip k ^ 2 / (2 * (m : ℝ)) -
      (oddRecip k - oddRecip (k + m)) / (4 * (m : ℝ) ^ 2) := by
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * ((k : ℝ) + (m : ℝ)) + 1 ≠ 0 := by positivity
  unfold oddRecip
  push_cast
  field_simp
  ring

private lemma reciprocal_product_sum (m : ℕ) (hm : 0 < m) :
    (∑' k, oddRecip k ^ 2 * oddRecip (k + m)) =
      Real.pi ^ 2 / (16 * (m : ℝ)) - (MetaMathlibExt.oddHarmonic m : ℝ) / (4 * (m : ℝ) ^ 2) := by
  have ht := (summable_oddRecip_sq.hasSum.tendsto_sum_nat.div_const (2 * (m : ℝ))).sub
    ((shiftedOdd_limit m).div_const (4 * (m : ℝ) ^ 2))
  have he (N : ℕ) : (∑ k ∈ range N, oddRecip k ^ 2) / (2 * (m : ℝ)) -
      (∑ k ∈ range N, (oddRecip k - oddRecip (k + m))) / (4 * (m : ℝ) ^ 2) =
        ∑ k ∈ range N, oddRecip k ^ 2 * oddRecip (k + m) := by
    simp only [sum_div, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    exact (reciprocal_product_fraction m k hm).symm
  have hv := tendsto_nhds_unique (summable_reciprocal_product m).hasSum.tendsto_sum_nat
    (ht.congr he)
  rw [hv, oddRecip_sq_sum]
  rw [oddHarmonic_cast_eq_sum]
  ring

private noncomputable def stepValue (m : ℕ) : ℝ :=
  Real.pi ^ 2 / (4 * (m : ℝ)) - (MetaMathlibExt.oddHarmonic m : ℝ) / (m : ℝ) ^ 2 - 4 * oddRecip m

private lemma thetaValue_recurrence (n : ℕ) :
    thetaValue (n + 1) + thetaValue n = stepValue (n + 1) := by
  have hsum := (summable_reciprocal_product (n + 1)).tsum_eq_zero_add
  rw [reciprocal_product_sum (n + 1) (by omega)] at hsum
  simp only [oddRecip, Nat.cast_zero, mul_zero, zero_add, div_one, one_pow, one_mul] at hsum
  unfold thetaValue
  rw [← Summable.tsum_add (summable_thetaValue (n + 1)) (summable_thetaValue n)]
  have he (k : ℕ) : realDifference (k + 1 + (n + 1)) * oddRecip (k + 1) ^ 2 +
      realDifference (k + 1 + n) * oddRecip (k + 1) ^ 2 =
        4 * (oddRecip (k + 1) ^ 2 * oddRecip (k + 1 + (n + 1))) := by
    rw [← add_mul, ← Nat.add_assoc, realDifference_recurrence]
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  unfold stepValue
  have hsum' : Real.pi ^ 2 / (16 * ((n + 1 : ℕ) : ℝ)) -
      (MetaMathlibExt.oddHarmonic (n + 1) : ℝ) / (4 * ((n + 1 : ℕ) : ℝ) ^ 2) =
      oddRecip (n + 1) + ∑' k, oddRecip (k + 1) ^ 2 * oddRecip (k + 1 + (n + 1)) := hsum
  linear_combination -4 * hsum'

private lemma thetaValue_two_step (n : ℕ) :
    thetaValue (n + 2) - thetaValue n = stepValue (n + 2) - stepValue (n + 1) := by
  have h1 := thetaValue_recurrence n
  have h2 := thetaValue_recurrence (n + 1)
  linarith

private lemma thetaValue_one :
    thetaValue 1 = 5 / 3 - (1 - Real.catalanConstant) * Real.pi +
      (1 - Real.log 2) * Real.pi ^ 2 / 4 - 7 / 4 * (riemannZeta 3).re := by
  have h := thetaValue_recurrence 0
  rw [thetaValue_zero] at h
  norm_num [stepValue, MetaMathlibExt.oddHarmonic, sum_range_succ, oddRecip] at h
  linarith

private lemma thetaValue_two :
    thetaValue 2 = -14 / 5 + (1 - Real.catalanConstant) * Real.pi +
      (Real.log 2 - 1 / 2) * Real.pi ^ 2 / 4 + 7 / 4 * (riemannZeta 3).re := by
  have h := thetaValue_recurrence 1
  rw [thetaValue_one] at h
  norm_num [stepValue, MetaMathlibExt.oddHarmonic, sum_range_succ, oddRecip] at h
  linarith

private lemma harmonic_succ_real (m : ℕ) :
    (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m : ℝ) + 1) := by
  rw [harmonic_succ]
  push_cast
  simp only [one_div]

private lemma harmonic_odd (m : ℕ) :
    (MetaMathlibExt.oddHarmonic (m + 1) : ℝ) =
      (harmonic (2 * m + 1) : ℝ) - (harmonic m : ℝ) / 2 := by
  rw [oddHarmonic_succ, MetaMathlibExt.oddHarmonic_eq_harmonic, harmonic_succ_real]
  unfold oddRecip
  push_cast
  ring

private lemma oddHarmonic_even (j : ℕ) (hj : 1 ≤ j) :
    (MetaMathlibExt.oddHarmonic (2 * j) : ℝ) = (harmonic (4 * j - 1) : ℝ) -
      (harmonic (2 * j - 1) : ℝ) / 2 := by
  have h1 : 2 * j - 1 + 1 = 2 * j := by omega
  have h2 : 2 * (2 * j - 1) + 1 = 4 * j - 1 := by omega
  simpa only [h1, h2] using harmonic_odd (2 * j - 1)

private noncomputable def oddCorrection (j : ℕ) : ℝ :=
  -1 / 8 * ((4 * (j : ℝ) + 1) * ((harmonic (2 * j - 1) : ℝ) -
    2 * (harmonic (4 * j - 1) : ℝ)) / ((j : ℝ) ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) -
  1 / ((2 * (j : ℝ) + 1) ^ 2 * (4 * (j : ℝ) + 1)) -
  Real.pi ^ 2 / 8 * (1 / ((j : ℝ) * (2 * (j : ℝ) + 1)))

private noncomputable def evenCorrection (j : ℕ) : ℝ :=
  -1 / 8 * ((3 + 4 * (j : ℝ)) * ((harmonic (2 * j - 1) : ℝ) -
    2 * (harmonic (4 * j - 1) : ℝ)) / (((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) + 1) ^ 2)) -
  (4 * (j : ℝ) ^ 3 + (j : ℝ) ^ 2 - 4 * (j : ℝ) - 2) /
    (((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) + 1) ^ 2 *
      (4 * (j : ℝ) + 3) * (4 * (j : ℝ) + 1)) -
  Real.pi ^ 2 / 8 * (1 / (((j : ℝ) + 1) * (2 * (j : ℝ) + 1)))

private lemma stepValue_odd (j : ℕ) (hj : 1 ≤ j) :
    stepValue (2 * j + 1) - stepValue (2 * j) =
      oddCorrection j + 4 * (altOdd (2 * j) + altOdd (2 * j + 1)) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have h21 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h41 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h43 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  unfold stepValue oddCorrection
  rw [oddHarmonic_succ, oddHarmonic_even j hj]
  simp only [altOdd, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul]
  unfold oddRecip
  push_cast
  field_simp
  ring

private lemma stepValue_even (j : ℕ) (hj : 1 ≤ j) :
    stepValue (2 * j + 2) - stepValue (2 * j + 1) =
      evenCorrection j - 4 * (altOdd (2 * j + 1) + altOdd (2 * j + 2)) := by
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h21 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h41 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h43 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  have h45 : 4 * (j : ℝ) + 5 ≠ 0 := by positivity
  unfold stepValue evenCorrection
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, oddHarmonic_succ,
    oddHarmonic_succ, oddHarmonic_even j hj]
  simp only [altOdd, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_mul,
    mul_neg_one, neg_neg]
  unfold oddRecip
  push_cast
  have h22 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma thetaValue_odd_param (r : ℕ) :
    thetaValue (2 * r + 1) = thetaValue 1 + (∑ j ∈ Icc 1 r, oddCorrection j) +
      4 * (partialOdd (2 * r + 2) - partialOdd 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht := thetaValue_two_step (2 * r + 1)
    have hc := stepValue_odd (r + 1) (by omega)
    have h1 : 2 * (r + 1) + 1 = 2 * r + 1 + 2 := by omega
    have h2 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [h1, h2] at hc
    rw [hc, ih] at ht
    rw [sum_Icc_succ_top (by omega)]
    have hp : partialOdd (2 * (r + 1) + 2) =
        partialOdd (2 * r + 2) + altOdd (2 * r + 2) + altOdd (2 * r + 3) := by
      rw [show 2 * (r + 1) + 2 = (2 * r + 2) + 1 + 1 by omega,
        partialOdd_succ, partialOdd_succ]
    rw [hp]
    ring_nf at ht ⊢
    linarith

private lemma thetaValue_even_param (r : ℕ) :
    thetaValue (2 * r + 2) = thetaValue 2 + (∑ j ∈ Icc 1 r, evenCorrection j) -
      4 * (partialOdd (2 * r + 3) - partialOdd 3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ht := thetaValue_two_step (2 * r + 2)
    have hc := stepValue_even (r + 1) (by omega)
    have h1 : 2 * (r + 1) + 2 = 2 * r + 2 + 2 := by omega
    have h2 : 2 * (r + 1) + 1 = 2 * r + 2 + 1 := by omega
    rw [h1, h2] at hc
    rw [hc, ih] at ht
    rw [sum_Icc_succ_top (by omega)]
    have hp : partialOdd (2 * (r + 1) + 3) =
        partialOdd (2 * r + 3) + altOdd (2 * r + 3) + altOdd (2 * r + 4) := by
      rw [show 2 * (r + 1) + 3 = (2 * r + 3) + 1 + 1 by omega,
        partialOdd_succ, partialOdd_succ]
    rw [hp]
    ring_nf at ht ⊢
    linarith

private lemma partialOdd_eq_Icc (n : ℕ) : partialOdd (n + 1) = 1 + ∑ j ∈ Icc 1 n, altOdd j := by
  induction n with
  | zero => simp [partialOdd, altOdd, oddRecip]
  | succ n ih =>
    rw [partialOdd_succ, ih, sum_Icc_succ_top (by omega)]
    ring

private lemma thetaValue_odd_closed (r : ℕ) (hr : 1 ≤ r) :
    thetaValue (2 * r + 1) = closedValue (2 * r + 1) := by
  have h0 : 2 * r + 1 ≠ 0 := by omega
  have h1 : 2 * r + 1 ≠ 1 := by omega
  have h2 : 2 * r + 1 ≠ 2 := by omega
  have ho : Odd (2 * r + 1) := ⟨r, rfl⟩
  have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
  rw [closedValue, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left ho, hdiv,
    thetaValue_odd_param, thetaValue_one]
  have hp : partialOdd (2 * r + 2) = 1 + ∑ j ∈ Icc 1 (2 * r + 1), altOdd j :=
    partialOdd_eq_Icc (2 * r + 1)
  have hp2 : partialOdd 2 = 2 / 3 := by
    norm_num [partialOdd, sum_range_succ, altOdd, oddRecip]
  rw [hp, hp2]
  simp only [oddCorrection, sum_sub_distrib, ← mul_sum]
  simp only [altOdd, oddRecip, mul_one_div]
  ring

private lemma thetaValue_even_closed (r : ℕ) (hr : 1 ≤ r) :
    thetaValue (2 * r + 2) = closedValue (2 * r + 2) := by
  have h0 : 2 * r + 2 ≠ 0 := by omega
  have h1 : 2 * r + 2 ≠ 1 := by omega
  have h2 : 2 * r + 2 ≠ 2 := by omega
  have ho : ¬ Odd (2 * r + 2) := by rw [Nat.odd_iff]; omega
  have hdiv : (2 * r + 2 - 2) / 2 = r := by omega
  rw [closedValue, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right ho, hdiv,
    thetaValue_even_param, thetaValue_two]
  have hp : partialOdd (2 * r + 3) = 1 + ∑ j ∈ Icc 1 (2 * r + 2), altOdd j :=
    partialOdd_eq_Icc (2 * r + 2)
  have hp3 : partialOdd 3 = 13 / 15 := by
    norm_num [partialOdd, sum_range_succ, altOdd, oddRecip]
  rw [hp, hp3]
  simp only [evenCorrection, sum_sub_distrib, ← mul_sum]
  simp only [altOdd, oddRecip, mul_one_div]
  ring

private lemma thetaValue_closed (n : ℕ) : thetaValue n = closedValue n := by
  by_cases h0 : n = 0
  · subst n
    simpa only [closedValue, ite_true, reduceCtorEq] using thetaValue_zero
  by_cases h1 : n = 1
  · subst n
    simpa only [closedValue, ite_true, ite_false, reduceCtorEq] using thetaValue_one
  by_cases h2 : n = 2
  · subst n
    simpa only [closedValue, ite_true, ite_false, reduceCtorEq,
      show (2 : ℕ) ≠ 1 by omega] using thetaValue_two
  rcases Nat.even_or_odd n with he | ho
  · have he' := Nat.even_iff.mp he
    have hn : n = 2 * ((n - 2) / 2) + 2 := by omega
    rw [hn]
    exact thetaValue_even_closed ((n - 2) / 2) (by omega)
  · obtain ⟨r, hr⟩ := ho
    rw [hr]
    exact thetaValue_odd_closed r (by omega)

private lemma target_summand (n k : ℕ) :
    (Complex.digamma ((2 * ((k + 1 : ℕ) : ℂ) + 2 * (n : ℂ) + 5) / 4) -
      Complex.digamma ((2 * ((k + 1 : ℕ) : ℂ) + 2 * (n : ℂ) + 3) / 4)) /
        (2 * ((k + 1 : ℕ) : ℂ) + 1) ^ 2 =
      ((realDifference (k + 1 + n) * oddRecip (k + 1) ^ 2 : ℝ) : ℂ) := by
  have h : Complex.digamma ((2 * ((k + 1 : ℕ) : ℂ) + 2 * (n : ℂ) + 5) / 4) -
      Complex.digamma ((2 * ((k + 1 : ℕ) : ℂ) + 2 * (n : ℂ) + 3) / 4) =
        digammaDifference (k + 1 + n) := by
    unfold digammaDifference
    push_cast
    congr 2 <;> ring
  rw [h, digammaDifference_formula]
  change ((realDifference (k + 1 + n) : ℝ) : ℂ) / _ = _
  simp only [Complex.ofReal_mul, oddRecip, Complex.ofReal_pow, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
  norm_num only [Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv, one_mul, inv_pow]

/-- For every natural shift `n`, the series
`∑_{k ≥ 1} (ψ((2k + 2n + 5)/4) − ψ((2k + 2n + 3)/4))/(2k + 1)²`
has the following real value, viewed in `ℂ`, where `G` is Catalan's constant, `H_m` is the
`m`-th harmonic number, and all sums below run over the stated inclusive ranges. For `n = 0`:
`−4 + (1 − G)π + (π²/4) log 2 + (7/4) Re ζ(3)`. For `n = 1`:
`5/3 − (1 − G)π + (1 − log 2) π²/4 − (7/4) Re ζ(3)`. For `n = 2`:
`−14/5 + (1 − G)π + (log 2 − 1/2) π²/4 + (7/4) Re ζ(3)`. For odd `n ≥ 3`:
`3 − (1/8) ∑_{j=1}^{(n−1)/2} (4j+1)(H_{2j−1} − 2H_{4j−1}) / (j²(2j+1)²)
− ∑_{j=1}^{(n−1)/2} 1 / ((2j+1)²(4j+1)) + 4 ∑_{j=1}^{n} (−1)^j / (2j+1) − (1 − G)π
+ (1 − log 2 − (1/2) ∑_{j=1}^{(n−1)/2} 1 / (j(2j+1))) π²/4 − (7/4) Re ζ(3)`.
For even `n ≥ 4`:
`−10/3 − (1/8) ∑_{j=1}^{(n−2)/2} (3+4j)(H_{2j−1} − 2H_{4j−1}) / ((j+1)²(2j+1)²)
− ∑_{j=1}^{(n−2)/2} (4j³+j²−4j−2) / ((j+1)²(2j+1)²(4j+3)(4j+1))
− 4 ∑_{j=1}^{n} (−1)^j / (2j+1) + (1 − G)π
+ (log 2 − 1/2 − (1/2) ∑_{j=1}^{(n−2)/2} 1 / ((j+1)(2j+1))) π²/4 + (7/4) Re ζ(3)`.
The Lean summation index starts at zero, so its first term corresponds to `k = 1` in the formula
above. This is Theorem 1 of Abdulsalam's paper. -/
theorem hasSum_digamma_sub_div_odd_sq (n : ℕ) :
    HasSum (fun k : ℕ =>
      (Complex.digamma ((2 * ((k + 1 : ℕ) : ℂ) + 2 * (n : ℂ) + 5) / 4) -
        Complex.digamma ((2 * ((k + 1 : ℕ) : ℂ) + 2 * (n : ℂ) + 3) / 4)) /
          (2 * ((k + 1 : ℕ) : ℂ) + 1) ^ 2)
    ((if n = 0 then
      -4 + (1 - Real.catalanConstant) * Real.pi + Real.pi ^ 2 / 4 * Real.log 2 +
        7 / 4 * (riemannZeta 3).re
    else if n = 1 then
      5 / 3 - (1 - Real.catalanConstant) * Real.pi + (1 - Real.log 2) * Real.pi ^ 2 / 4 -
        7 / 4 * (riemannZeta 3).re
    else if n = 2 then
      -14 / 5 + (1 - Real.catalanConstant) * Real.pi +
        (Real.log 2 - 1 / 2) * Real.pi ^ 2 / 4 + 7 / 4 * (riemannZeta 3).re
    else if Odd n then
      3 - 1 / 8 * (∑ j ∈ Finset.Icc 1 ((n - 1) / 2),
          (4 * (j : ℝ) + 1) * ((harmonic (2 * j - 1) : ℝ) -
            2 * (harmonic (4 * j - 1) : ℝ)) / ((j : ℝ) ^ 2 * (2 * (j : ℝ) + 1) ^ 2))
        - (∑ j ∈ Finset.Icc 1 ((n - 1) / 2),
          1 / ((2 * (j : ℝ) + 1) ^ 2 * (4 * (j : ℝ) + 1)))
        + 4 * (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1))
        - (1 - Real.catalanConstant) * Real.pi
        + (1 - Real.log 2 - 1 / 2 *
          ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), 1 / ((j : ℝ) * (2 * (j : ℝ) + 1))) *
          Real.pi ^ 2 / 4 - 7 / 4 * (riemannZeta 3).re
    else
      -10 / 3 - 1 / 8 * (∑ j ∈ Finset.Icc 1 ((n - 2) / 2),
          (3 + 4 * (j : ℝ)) * ((harmonic (2 * j - 1) : ℝ) -
            2 * (harmonic (4 * j - 1) : ℝ)) /
            (((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) + 1) ^ 2))
        - (∑ j ∈ Finset.Icc 1 ((n - 2) / 2),
          (4 * (j : ℝ) ^ 3 + (j : ℝ) ^ 2 - 4 * (j : ℝ) - 2) /
            (((j : ℝ) + 1) ^ 2 * (2 * (j : ℝ) + 1) ^ 2 *
              (4 * (j : ℝ) + 3) * (4 * (j : ℝ) + 1)))
        - 4 * (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1))
        + (1 - Real.catalanConstant) * Real.pi
        + (Real.log 2 - 1 / 2 - 1 / 2 *
          ∑ j ∈ Finset.Icc 1 ((n - 2) / 2), 1 / (((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) *
          Real.pi ^ 2 / 4 + 7 / 4 * (riemannZeta 3).re : ℝ) : ℂ) := by
  simp_rw [target_summand]
  apply Complex.hasSum_ofReal.mpr
  change HasSum _ (closedValue n)
  rw [← thetaValue_closed]
  exact (summable_thetaValue n).hasSum

end Complex
