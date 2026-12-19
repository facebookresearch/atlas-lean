/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An alternating binomial sum weighted by powers of two

Pascal's identity moves one degree from the power of two into an alternating
binomial transform. At degree zero the binomial theorem evaluates the sum:
only even indices survive. Reindexing gives the two parity cases.
-/

namespace MetaMathlibExt

open Finset

private def alternatingTransform (n : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * f k

private theorem alternatingTransform_succ (n : ℕ) (f : ℕ → ℚ) :
    alternatingTransform (n + 1) f =
      alternatingTransform n f - alternatingTransform n (fun k => f (k + 1)) := by
  let g (k : ℕ) : ℚ := (-1 : ℚ) ^ k * (n.choose k : ℚ) * f k
  have htail : (∑ k ∈ range (n + 1), g (k + 1)) = alternatingTransform n f - f 0 := by
    have hs : (∑ k ∈ range (n + 2), g k) = alternatingTransform n f := by
      rw [sum_range_succ]
      simp [g, alternatingTransform]
    rw [sum_range_succ'] at hs
    have hzero : g 0 = f 0 := by simp [g]
    rw [hzero] at hs
    linarith
  have hshift :
      (∑ k ∈ range (n + 1), (-1 : ℚ) ^ (k + 1) * (n.choose k : ℚ) * f (k + 1)) =
        -alternatingTransform n (fun k => f (k + 1)) := by
    unfold alternatingTransform
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [pow_succ]; ring
  conv_lhs => unfold alternatingTransform
  rw [sum_range_succ' _ (n + 1)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  simp_rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul]
  rw [sum_add_distrib, hshift]
  change -alternatingTransform n (fun k => f (k + 1)) +
    (∑ k ∈ range (n + 1), g (k + 1)) + f 0 = _
  rw [htail]
  ring

private def powerMoment (i : ℕ) : ℚ := (2 : ℚ) ^ i / (i + 1)

private def weightedSum (m n : ℕ) : ℚ :=
  alternatingTransform n (fun k => powerMoment (k + m))

private theorem weightedSum_succ (m n : ℕ) :
    weightedSum (m + 1) n = weightedSum m n - weightedSum m (n + 1) := by
  have h : weightedSum m (n + 1) = weightedSum m n - weightedSum (m + 1) n := by
    simpa only [weightedSum, Nat.add_right_comm _ 1 m, Nat.add_assoc] using
      alternatingTransform_succ n (fun k => powerMoment (k + m))
  linarith

private theorem weightedSum_transform (m n : ℕ) :
    weightedSum m n = alternatingTransform m (fun j => weightedSum 0 (j + n)) := by
  induction m generalizing n with
  | zero => simp [alternatingTransform]
  | succ m ih =>
    rw [weightedSum_succ, ih n, ih (n + 1), alternatingTransform_succ]
    simp only [Nat.add_right_comm _ 1 n, Nat.add_assoc]

private theorem weightedSum_zero (n : ℕ) :
    weightedSum 0 n = if Even n then 1 / ((n : ℚ) + 1) else 0 := by
  have hchoose (k : ℕ) : ((n : ℚ) + 1) * (n.choose k : ℚ) =
      ((n + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hmul : 2 * ((n : ℚ) + 1) * weightedSum 0 n =
      -(∑ k ∈ range (n + 1), (-2 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ)) := by
    unfold weightedSum alternatingTransform
    rw [mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    simp only [powerMoment, Nat.add_zero]
    calc
      _ = (-1 : ℚ) ^ k * 2 ^ (k + 1) * (((n : ℚ) + 1) * (n.choose k : ℚ)) / (k + 1) := by
        rw [pow_succ (2 : ℚ)]
        ring
      _ = (-1 : ℚ) ^ k * 2 ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) := by
        rw [hchoose]
        field_simp
      _ = _ := by rw [neg_pow (2 : ℚ), pow_succ (-1 : ℚ)]; ring
  have hbin : (-1 : ℚ) ^ (n + 1) =
      (∑ k ∈ range (n + 1), (-2 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ)) + 1 := by
    calc
      _ = ((-2 : ℚ) + 1) ^ (n + 1) := by norm_num
      _ = _ := by rw [add_pow, sum_range_succ' _ (n + 1)]; simp
  apply mul_left_cancel₀ (show (2 : ℚ) * ((n : ℚ) + 1) ≠ 0 by positivity)
  rw [hmul]
  by_cases hn : Even n
  · rw [pow_succ, hn.neg_one_pow, one_mul] at hbin
    rw [ite_eq_left hn]
    calc
      _ = (2 : ℚ) := by linarith
      _ = _ := by field_simp
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    rw [pow_succ, ho.neg_one_pow, neg_mul_neg, one_mul] at hbin
    rw [ite_eq_right hn, mul_zero]
    linarith

private theorem sum_even_indices (m : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (m + 1), if Even j then f j else 0) =
      ∑ k ∈ range (m / 2 + 1), f (2 * k) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨k, by omega⟩⟩
  · intro a _ b _ hab
    omega
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hj
    exact ⟨k, mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem sum_odd_indices (m : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (m + 1), if Odd j then f j else 0) =
      ∑ k ∈ Icc 1 ((m + 1) / 2), f (2 * k - 1) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => 2 * k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨k - 1, by omega⟩⟩
  · intro a ha b hb hab
    have ha' := (mem_Icc.mp ha).1
    have hb' := (mem_Icc.mp hb).1
    omega
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hj
    exact ⟨k + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intros
    rfl

/-- **Alternating binomial sum of $2^{k+m}/(k+m+1)$.** For all natural numbers $m$ and $n$, the
rational number $S = \sum_{k=0}^{n} (-1)^k \binom{n}{k} \frac{2^{k+m}}{k+m+1}$ satisfies
$$S = \sum_{k=0}^{\lfloor m/2 \rfloor} \frac{\binom{m}{2k}}{2k+n+1}$$
when $n$ is even, and
$$S = -\sum_{k=1}^{\lfloor (m+1)/2 \rfloor} \frac{\binom{m}{2k-1}}{2k+n}$$
when $n$ is odd.

Source: Kunle Adegoke, *A Short Proof of Knuth's Old Sum, Generalizations and Related
Sums*, INTEGERS 26 (2026), Article A19, Proposition 2 (`integers-2026-A19-prop-2`). -/
public theorem sum_neg_one_pow_choose_two_pow_div_add_one (m n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℚ) ^ k * (n.choose k : ℚ) * 2 ^ (k + m) / (k + m + 1) =
      if Even n then ∑ k ∈ range (m / 2 + 1), (m.choose (2 * k) : ℚ) / (2 * k + n + 1)
      else -∑ k ∈ Icc 1 ((m + 1) / 2), (m.choose (2 * k - 1) : ℚ) / (2 * k + n) := by
  have hleft : (∑ k ∈ range (n + 1),
      (-1 : ℚ) ^ k * (n.choose k : ℚ) * 2 ^ (k + m) / (k + m + 1)) = weightedSum m n := by
    simp only [weightedSum, alternatingTransform, powerMoment, Nat.cast_add, mul_div_assoc]
  rw [hleft, weightedSum_transform]
  unfold alternatingTransform
  simp only [weightedSum_zero]
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    calc
      _ = ∑ j ∈ range (m + 1), if Even j then (m.choose j : ℚ) / ((j : ℚ) + n + 1) else 0 := by
        apply sum_congr rfl
        intro j _
        by_cases hj : Even j
        · rw [ite_eq_left hj, ite_eq_left (hj.add hn), hj.neg_one_pow, one_mul, Nat.cast_add]
          ring
        · have hodd : Odd (j + n) := (Nat.not_even_iff_odd.mp hj).add_even hn
          simp [hj, Nat.not_even_iff_odd.mpr hodd]
      _ = _ := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          sum_even_indices m (fun j => (m.choose j : ℚ) / ((j : ℚ) + n + 1))
  · rw [ite_eq_right hn]
    have hno : Odd n := Nat.not_even_iff_odd.mp hn
    calc
      _ = -(∑ j ∈ range (m + 1), if Odd j then (m.choose j : ℚ) / ((j : ℚ) + n + 1) else 0) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        by_cases hj : Odd j
        · rw [ite_eq_left hj, ite_eq_left (hj.add_odd hno), hj.neg_one_pow, Nat.cast_add]
          ring
        · have hodd : Odd (j + n) := (Nat.not_odd_iff_even.mp hj).add_odd hno
          simp [hj, Nat.not_even_iff_odd.mpr hodd]
      _ = _ := by
        rw [sum_odd_indices]
        congr 1
        apply sum_congr rfl
        intro k hk
        have hlo := (mem_Icc.mp hk).1
        have hcast : ((2 * k - 1 : ℕ) : ℚ) + n + 1 = 2 * (k : ℚ) + n := by
          exact_mod_cast (show 2 * k - 1 + n + 1 = 2 * k + n by omega)
        rw [hcast]

end MetaMathlibExt
