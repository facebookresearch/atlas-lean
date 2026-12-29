/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Tactic.LinearCombination
public import MathlibExt.NumberTheory.Digits.BasePhiRepresentations
public import MathlibExt.NumberTheory.Digits.BeattySetComplement

/-!
# The nonnegative digits of a base phi expansion

Read those digits with weights $F_{i+2}$ and $F_i$, giving totals $M$ and $A$ respectively.
If the negative digits have value $x$, then $M-N=(2-\varphi)A-x$. To show that this integer
counts the terms of the generalized Beatty sequence below $N$, we also evaluate the nonnegative
digits at the conjugate of $\varphi$. This avoids tracking carries between expansions.
-/

open scoped goldenRatio

namespace MetaMathlibExt

open BasePhiRepresentations

-- Reflect the exponents of a tail to bound its absolute contributions by a base phi value.
-- If the negative part reaches φ⁻¹, position zero is unavailable on the other side.
private theorem radix_bounds {S : Finset ℤ} (hS : IsBergmanExpansion S) :
    let x := basePhiValue (S.filter (· < 0))
    let w := ∑ i ∈ S.filter (0 ≤ ·), ψ ^ i
    0 ≤ x ∧ x < 1 ∧ -1 < w ∧ w < φ ∧ (φ - 1 ≤ x → w < φ - 1) := by
  let P := S.filter (0 ≤ ·)
  let Q := S.filter (· < 0)
  have hQ : IsBergmanExpansion Q := fun i hi hi' =>
    hS i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi').1
  have bound (f : ℤ → ℝ) (k : ℤ) (hf : ∀ i, f i ≤ |ψ ^ i|)
      (hk : ∀ i ∈ P, i ≤ k → f i ≤ 0) : ∑ i ∈ P, f i < φ ^ (-k) := by
    let T := P.filter (k < ·)
    have hT : IsBergmanExpansion (T.image Neg.neg) := by
      intro j hj hj'
      obtain ⟨a, ha, ha'⟩ := Finset.mem_image.mp hj
      obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hj'
      have sub : T ⊆ S := (Finset.filter_subset _ P).trans (Finset.filter_subset _ S)
      exact hS b (sub hb) (by rw [show b + 1 = a by omega]; exact sub ha)
    calc
      ∑ i ∈ P, f i ≤ ∑ i ∈ T, f i := by
        apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
        exact fun i hi h => hk i hi (le_of_not_gt fun h' => h (Finset.mem_filter.mpr ⟨hi, h'⟩))
      _ ≤ basePhiValue (T.image Neg.neg) := by
        rw [basePhiValue, Finset.sum_image neg_injective.injOn]
        refine Finset.sum_le_sum fun i hi => (hf i).trans_eq ?_
        have hi₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        rw [← Int.toNat_of_nonneg hi₀, zpow_natCast, abs_pow, abs_of_neg Real.goldenConj_neg,
          ← Real.inv_goldenRatio, inv_pow, zpow_neg, zpow_natCast]
      _ < φ ^ (-k) := by
        apply bergman_value_lt hT
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        exact neg_lt_neg (Finset.mem_filter.mp hi).2
  have hinv : φ ^ (-1 : ℤ) = φ - 1 := by
    rw [zpow_neg_one, Real.inv_goldenRatio]
    linarith [Real.goldenRatio_add_goldenConj]
  refine ⟨Finset.sum_nonneg fun i _ => (zpow_pos Real.goldenRatio_pos i).le, ?_, ?_, ?_, ?_⟩
  · simpa using bergman_value_lt hQ (k := 0) (fun i hi => (Finset.mem_filter.mp hi).2)
  · have h := bound (fun i => -(ψ ^ i)) 0 (fun _ => neg_le_abs _) (by
      intro i hi hi'
      have := (Finset.mem_filter.mp hi).2
      simp [show i = 0 by omega])
    simpa [Finset.sum_neg_distrib, neg_lt] using h
  · simpa using bound (fun i => ψ ^ i) (-1) (fun _ => le_abs_self _) (by
      intro i hi hi'
      have := (Finset.mem_filter.mp hi).2
      omega)
  · intro hx
    have hz : 0 ∉ S := by
      intro h
      apply (not_lt_of_ge hx)
      rw [← hinv]
      apply bergman_value_lt hQ
      intro i hi
      obtain ⟨hiS, hi₀⟩ := Finset.mem_filter.mp hi
      have : i + 1 ≠ 0 := fun he => hS i hiS (he ▸ h)
      omega
    rw [← hinv]
    apply bound (fun i => ψ ^ i) 1 (fun _ => le_abs_self _)
    intro i hi hi'
    obtain ⟨hiS, hi₀⟩ := Finset.mem_filter.mp hi
    have : i ≠ 0 := fun he => hz (he ▸ hiS)
    rw [show i = 1 by omega, zpow_one]
    exact Real.goldenConj_neg.le

-- Write M = N + k. The conjugate gives the integer error w - x = N + 2k - 3A.
-- For x > φ - 1 the floor at k + 1 can be smaller by one, but then w - x is negative.
private theorem beatty_count {A M N : ℕ} {x w : ℝ}
    (hb : 0 ≤ x ∧ x < 1 ∧ -1 < w ∧ w < φ ∧ (φ - 1 ≤ x → w < φ - 1))
    (hv : (N : ℝ) = M - (2 - φ) * A + x) (hw : w = M - (φ + 1) * A) :
    M = N + ((Finset.Icc 1 N).filter (fun n => generalizedBeatty 3 1 1 n < N)).card := by
  obtain ⟨hx, hx', hw₁, hw₂, hsmall⟩ := hb
  have hNM : N ≤ M := by
    have : (N : ℝ) < M + 1 := by
      linarith only [hv, hx', mul_nonneg (sub_nonneg.mpr Real.goldenRatio_lt_two.le)
        (Nat.cast_nonneg (α := ℝ) A)]
    exact Nat.le_of_lt_succ (by exact_mod_cast this)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  push_cast at hv hw
  have hA : (A : ℝ) = (φ + 1) * (k + x) := by
    linear_combination (φ + 1) * hv + (A : ℝ) * Real.goldenRatio_sq
  have he : w - x = N + 2 * (k : ℝ) - 3 * A := by linarith only [hv, hw]
  have hset : (Finset.Icc 1 N).filter (fun n => generalizedBeatty 3 1 1 n < N) =
      Finset.Icc 1 k := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, generalizedBeatty, one_mul]
    constructor
    · rintro ⟨⟨hn, _⟩, hlt⟩
      refine ⟨hn, le_of_not_gt fun hkn => ?_⟩
      have hmul : ((k : ℝ) + 1) * φ ≤ n * φ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) Real.goldenRatio_pos.le
      by_cases h : x ≤ φ - 1
      · have hf : (A : ℤ) - k ≤ ⌊(n : ℝ) * φ⌋ := by
          rw [Int.le_floor]
          push_cast
          linarith only [hA, hmul, Real.goldenRatio_sq,
            mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ φ + 1)]
        have he' : N + 2 * k < 3 * A + 2 := by
          exact_mod_cast (show (N : ℝ) + 2 * k < 3 * A + 2 by
            linarith only [he, hw₂, hx, Real.goldenRatio_lt_two])
        omega
      · have hf : (A : ℤ) - k - 1 ≤ ⌊(n : ℝ) * φ⌋ := by
          rw [Int.le_floor]
          push_cast
          linarith only [hA, hmul, mul_le_mul_of_nonneg_left hx'.le (by positivity : 0 ≤ φ + 1)]
        have he' : N + 2 * k < 3 * A := by
          exact_mod_cast (show (N : ℝ) + 2 * k < 3 * A by
            linarith only [he, hsmall (le_of_not_ge h), h])
        omega
    · rintro ⟨hn, hnk⟩
      have hfloor : (⌊(n : ℝ) * φ⌋ : ℝ) < n * φ :=
        (Int.floor_le _).lt_of_ne ((Real.goldenRatio_irrational.natCast_mul
          (show n ≠ 0 by omega)).ne_int _).symm
      have hf : ⌊(n : ℝ) * φ⌋ + k < (A : ℤ) := by
        have hmul : (n : ℝ) * φ ≤ k * φ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnk) Real.goldenRatio_pos.le
        have : (⌊(n : ℝ) * φ⌋ : ℝ) + k < A := by
          linarith only [hA, hfloor, hmul, mul_nonneg (by positivity : 0 ≤ φ + 1) hx]
        exact_mod_cast this
      have he' : 3 * A < N + 2 * k + 2 := by
        exact_mod_cast (show 3 * (A : ℝ) < N + 2 * k + 2 by linarith only [he, hw₁, hx'])
      have : 0 ≤ ⌊(n : ℝ) * φ⌋ := Int.floor_nonneg.mpr (by positivity)
      omega
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

private theorem positive_weight {N : ℕ} {S : Finset ℤ} (hS : IsBasePhiExpansion N S) :
    ∑ i ∈ S.filter (0 ≤ ·), Nat.fib (i.toNat + 2) =
      N + ((Finset.Icc 1 N).filter (fun n => generalizedBeatty 3 1 1 n < N)).card := by
  let P := S.filter (0 ≤ ·)
  let A := ∑ i ∈ P, Nat.fib i.toNat
  let M := ∑ i ∈ P, Nat.fib (i.toNat + 2)
  have eval (u t : ℝ) (h : ∀ n : ℕ, (Nat.fib (n + 1) : ℝ) - t * Nat.fib n = u ^ n) :
      ∑ i ∈ P, u ^ i = (M : ℝ) - (1 + t) * A := by
    simp only [M, A, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hu := h i.toNat
    rw [← zpow_natCast, Int.toNat_of_nonneg (Finset.mem_filter.mp hi).2] at hu
    rw [Nat.fib_add_two, Nat.cast_add, ← hu]
    ring
  apply beatty_count (A := A) (radix_bounds hS.1)
  · have hs : basePhiValue P + basePhiValue (S.filter (· < 0)) = N := by
      simpa only [basePhiValue, P, not_le] using
        (Finset.sum_filter_add_sum_filter_not S (0 ≤ ·) (fun i => φ ^ i)).trans hS.2
    rw [basePhiValue, eval φ ψ Real.fib_succ_sub_goldenConj_mul_fib,
      show 1 + ψ = 2 - φ by linarith [Real.goldenRatio_add_goldenConj]] at hs
    exact hs.symm
  · rw [add_comm φ 1]
    exact eval ψ φ Real.fib_succ_sub_goldenRatio_mul_fib

/-- **Embedding of base phi expansions into Zeckendorf expansions.** Let $\varphi$ be the golden
ratio and let $F_j$ be the Fibonacci numbers, $F_0 = 0$, $F_1 = F_2 = 1$. For a natural number $M$
let $Z(M)$ be the set of indices $i \ge 0$ such that $F_{i+2}$ occurs in the Zeckendorf
representation of $M$, so that $M = \sum_{i \in Z(M)} F_{i+2}$. Let $N$ be a natural number, let
$S$ be a base phi expansion of $N$ (the set of positions of its digits $1$), and let $s(N)$ be the
number of integers $n$ with $1 \le n \le N$ and $3 \lfloor n \varphi \rfloor + n + 1 < N$. Then
$\{i \in S : i \ge 0\} = Z(N + s(N))$.

Since $3 \lfloor n \varphi \rfloor + n + 1 > N$ for $n \ge N$, $s(N)$ is the number of all $n \ge 1$
with $3 \lfloor n \varphi \rfloor + n + 1 < N$, that is, the number of $M < N$ whose digit at
position $-1$ is $1$, as in the paper's proof. Both formulas for $s(N)$ printed in the paper are off
by one: $\max\{k : 3 \lfloor k \varphi \rfloor + k \le N\}$ gives $s(4) = 1$, but $Z(5) = \{3\}$
while $4 = \varphi^2 + 1 + \varphi^{-2}$ has nonnegative positions $\{0, 2\}$; and
$\max\{k : 3 \lfloor k \varphi \rfloor + k + 1 \le N\} - 1$ gives $s(6) = 0$, but
$Z(6) = \{0, 3\}$ while $6 = \varphi^3 + \varphi + \varphi^{-4}$ has nonnegative positions
$\{1, 3\}$.

Source: F. Michel Dekking, *The Structure of Base Phi Expansions*, INTEGERS 24
(2024), Article A24, Theorem 1 (`integers-2024-A24-thm-1`). -/
public theorem basePhi_positive_part_eq_zeckendorf (N : ℕ) (S : Finset ℤ)
    (hS : IsBasePhiExpansion N S) :
    S.filter (0 ≤ ·) =
      ((Nat.zeckendorf
          (N + ((Finset.Icc 1 N).filter (fun n => generalizedBeatty 3 1 1 n < N)).card)).map
        (fun k : ℕ => (k : ℤ) - 2)).toFinset := by
  let P := S.filter (0 ≤ ·)
  let l := P.sort (· ≥ ·)
  let shift (i : ℤ) := i.toNat + 2
  have mem (i : ℤ) : i ∈ l ↔ i ∈ S ∧ 0 ≤ i := (Finset.mem_sort _).trans Finset.mem_filter
  have hrep : (l.map shift).IsZeckendorfRep := by
    apply List.Pairwise.isChain
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨P.sortedGT_sort.pairwise.imp_of_mem ?_, by simp, ?_⟩
    · intro a b ha hb hab
      obtain ⟨haS, ha₀⟩ := (mem a).mp ha
      obtain ⟨hbS, hb₀⟩ := (mem b).mp hb
      have : b + 1 ≠ a := fun h => hS.1 b hbS (h ▸ haS)
      unfold shift
      omega
    · simp [shift]
  have hsum : ((l.map shift).map Nat.fib).sum = ∑ i ∈ P, Nat.fib (i.toNat + 2) := by
    rw [List.map_map, ← List.sum_toFinset _ (P.sort_nodup (· ≥ ·)), Finset.sort_toFinset]
    rfl
  rw [← positive_weight hS, ← hsum, Nat.zeckendorf_sum_fib hrep, List.map_map]
  ext i
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, mem, Function.comp_apply, shift]
  constructor
  · exact fun hi => ⟨i, hi, by omega⟩
  · rintro ⟨j, hj, he⟩
    rwa [show i = j by omega]

end MetaMathlibExt
