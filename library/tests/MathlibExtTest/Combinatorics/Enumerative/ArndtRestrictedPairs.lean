/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.ArndtRestrictedPairs

open MetaMathlibExt PowerSeries

-- With no allowed part, only the empty tuple remains.
private theorem emptyAlphabet : arndtGF (fun _ => False) = 1 := by
  have h := arndtGF_mul_one_sub_pairs (fun _ => False) id
  simpa [show (mk fun _ ↦ (0 : Polynomial ℤ)) = 0 by ext; simp] using h

-- A single allowed part gives a linear series, not arbitrary repetitions of that part.
private theorem singletonAlphabet : arndtGF (fun i => i = 1) = 1 + C Polynomial.X * X := by
  have h := arndtGF_mul_one_sub_pairs (fun i => i = 1) (by decide)
  have hpair (n : ℕ) : (((Finset.range n) ×ˢ (Finset.range n)).filter fun ij =>
      ij.2 < ij.1 ∧ ij.1 = 1 ∧ ij.2 = 1 ∧ ij.1 + ij.2 = n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_, hlt, ha, hb, _⟩ := Finset.mem_filter.mp hp
    omega
  have hX : (mk fun i ↦ if i = 1 then (1 : Polynomial ℤ) else 0) = X := by
    apply PowerSeries.ext
    simp [coeff_X]
  simpa [hpair, hX, show (mk fun _ ↦ (0 : Polynomial ℤ)) = 0 by ext; simp] using h

private abbrev pairCount (S : ℕ → Prop) [DecidablePred S] (n : ℕ) : ℕ :=
  (((Finset.range n) ×ˢ (Finset.range n)).filter fun p =>
    p.2 < p.1 ∧ S p.1 ∧ S p.2 ∧ p.1 + p.2 = n).card

-- Only pair counts through weight n enter the coefficient at weight n.
private theorem coeff_with_pairs (S : ℕ → Prop) [DecidablePred S] (hS : ¬ S 0)
    (n : ℕ) (w : ℕ → ℕ) (hw : ∀ i ≤ n, pairCount S i = w i) :
    coeff n (arndtGF S) = (if n = 0 then 1 else 0) + Polynomial.X * (if S n then 1 else 0) +
      Polynomial.X ^ 2 * ∑ i ∈ Finset.range (n + 1),
        (w i : Polynomial ℤ) * coeff (n - i) (arndtGF S) := by
  let Q := mk fun i => (pairCount S i : Polynomial ℤ)
  have h := arndtGF_mul_one_sub_pairs S hS
  change arndtGF S * (1 - C (Polynomial.X ^ 2) * Q) =
    1 + C Polynomial.X * mk (fun i => if S i then 1 else 0) at h
  rw [mul_sub, mul_one, sub_eq_iff_eq_add, mul_left_comm (arndtGF S), mul_comm (arndtGF S) Q] at h
  have hc := congrArg (coeff n) h
  simp only [map_add, coeff_one, coeff_C_mul, coeff_mk] at hc
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simp only [Q, coeff_mk] at hc
  rw [hc]
  congr 2
  exact Finset.sum_congr rfl fun i hi => by rw [hw i (Finset.mem_range_succ_iff.mp hi)]

private theorem count_of_coeff {S : ℕ → Prop} [DecidablePred S] {n k c : ℕ}
    (h : (coeff n (arndtGF S)).coeff k = (c : ℤ)) : arndtCompositionCount S n k = c := by
  rw [RestrictedArndt.coeff_coeff_arndtGF] at h
  exact_mod_cast h

-- The sparse set admits (3,1) and its paired repetitions, despite excluding the weight 4.
private theorem sparseAlphabet : arndtCompositionCount (fun i => i = 1 ∨ i = 3) 4 1 = 0 ∧
    arndtCompositionCount (fun i => i = 1 ∨ i = 3) 4 2 = 1 ∧
    arndtCompositionCount (fun i => i = 1 ∨ i = 3) 5 3 = 1 ∧
    arndtCompositionCount (fun i => i = 1 ∨ i = 3) 8 4 = 1 := by
  let S (i : ℕ) := i = 1 ∨ i = 3
  let w (i : ℕ) := if i = 4 then 1 else 0
  have hw : ∀ i ≤ 8, pairCount S i = w i := by
    intro i hi
    interval_cases i <;> decide
  have step (n : ℕ) (hn : n ≤ 8) :=
    coeff_with_pairs S (by decide) n w fun i hi => hw i (hi.trans hn)
  have h0 : coeff 0 (arndtGF S) = 1 := by
    rw [step 0 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have h1 : coeff 1 (arndtGF S) = Polynomial.X := by
    rw [step 1 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have h4 : coeff 4 (arndtGF S) = Polynomial.X ^ 2 := by
    rw [step 4 (by decide)]
    norm_num [S, w, Finset.sum_range_succ, h0]
  have h5 : coeff 5 (arndtGF S) = Polynomial.X ^ 3 := by
    rw [step 5 (by decide)]
    norm_num [S, w, Finset.sum_range_succ, h1]
    ring
  have h8 : coeff 8 (arndtGF S) = Polynomial.X ^ 4 := by
    rw [step 8 (by decide)]
    norm_num [S, w, Finset.sum_range_succ, h4]
    ring
  refine ⟨count_of_coeff ?_, count_of_coeff ?_, count_of_coeff ?_, count_of_coeff ?_⟩
  · change (coeff 4 (arndtGF S)).coeff 1 = _
    simp [h4, Polynomial.coeff_X_pow]
  · change (coeff 4 (arndtGF S)).coeff 2 = _
    simp [h4]
  · change (coeff 5 (arndtGF S)).coeff 3 = _
    simp [h5]
  · change (coeff 8 (arndtGF S)).coeff 4 = _
    simp [h8]

-- Counts alone cannot distinguish (3,1) from its reversal. Check the actual pair fiber.
private theorem sparsePair : (((Finset.range 4) ×ˢ (Finset.range 4)).filter fun ij =>
    ij.2 < ij.1 ∧ (ij.1 = 1 ∨ ij.1 = 3) ∧ (ij.2 = 1 ∨ ij.2 = 3) ∧ ij.1 + ij.2 = 4) =
      {(3, 1)} := by decide

-- At weight five, (4,1) and (3,2) both contribute to y², and the pairs (2,1) and (3,1)
-- can each be followed by a singleton to give two terms of length three.
private theorem boundedWeightFive : coeff 5 (arndtGF (fun i => 0 < i ∧ i ≤ 4)) =
    2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by
  let S (i : ℕ) := 0 < i ∧ i ≤ 4
  let w (i : ℕ) := if i = 3 ∨ i = 4 then 1 else if i = 5 then 2 else 0
  have hw : ∀ i ≤ 5, pairCount S i = w i := by
    intro i hi
    interval_cases i <;> decide
  have step (n : ℕ) (hn : n ≤ 5) :=
    coeff_with_pairs S (by decide) n w fun i hi => hw i (hi.trans hn)
  have h0 : coeff 0 (arndtGF S) = 1 := by
    rw [step 0 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have h1 : coeff 1 (arndtGF S) = Polynomial.X := by
    rw [step 1 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have h2 : coeff 2 (arndtGF S) = Polynomial.X := by
    rw [step 2 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  change coeff 5 (arndtGF S) = _
  rw [step 5 (by decide)]
  norm_num [S, w, Finset.sum_range_succ, h0, h1, h2]
  ring

private theorem boundedCounts : arndtCompositionCount (fun i => 0 < i ∧ i ≤ 4) 5 2 = 2 ∧
    arndtCompositionCount (fun i => 0 < i ∧ i ≤ 4) 5 1 = 0 := by
  refine ⟨count_of_coeff ?_, count_of_coeff ?_⟩ <;>
    norm_num [boundedWeightFive, Polynomial.coeff_add, Polynomial.coeff_natCast_mul,
      Polynomial.coeff_X_pow]

-- Positive odd parts are an infinite allowed set. At weight six, (5,1) contributes but
-- equality disqualifies (3,3). Both descending pairs have even weight, and no odd part is six.
private theorem oddParts : arndtCompositionCount (fun i => i % 2 = 1) 6 2 = 1 ∧
    arndtCompositionCount (fun i => i % 2 = 1) 6 1 = 0 := by
  let S (i : ℕ) := i % 2 = 1
  let w (i : ℕ) := if i = 4 ∨ i = 6 then 1 else 0
  have hw : ∀ i ≤ 6, pairCount S i = w i := by
    intro i hi
    interval_cases i <;> decide
  have step (n : ℕ) (hn : n ≤ 6) :=
    coeff_with_pairs S (by decide) n w fun i hi => hw i (hi.trans hn)
  have h0 : coeff 0 (arndtGF S) = 1 := by
    rw [step 0 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have h2 : coeff 2 (arndtGF S) = 0 := by
    rw [step 2 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have h6 : coeff 6 (arndtGF S) = Polynomial.X ^ 2 := by
    rw [step 6 (by decide)]
    norm_num [S, w, Finset.sum_range_succ, h0, h2]
  refine ⟨count_of_coeff ?_, count_of_coeff ?_⟩
  · change (coeff 6 (arndtGF S)).coeff 2 = _
    simp [h6]
  · change (coeff 6 (arndtGF S)).coeff 1 = _
    simp [h6, Polynomial.coeff_X_pow]

-- With minimum part two, weight one is impossible and weights two to four are singletons.
-- Weight five adds (3,2); weight seven admits (5,2), (4,3) and (3,2,2) as well as the singleton.
-- The two cleared sides have coefficient zero at weight five, where the pair factor first acts.
example : coeff 1 (arndtGF (fun i => 2 ≤ i)) = 0 ∧
    coeff 2 (arndtGF (fun i => 2 ≤ i)) = Polynomial.X ∧
    coeff 5 (arndtGF (fun i => 2 ≤ i)) = Polynomial.X + Polynomial.X ^ 2 ∧
    coeff 7 (arndtGF (fun i => 2 ≤ i)) =
      Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 ∧
    coeff 5 (arndtGF (fun i => 2 ≤ i) *
      (1 - X - X ^ 2 + X ^ 3 - X ^ 5 * C (Polynomial.X ^ 2))) = 0 ∧
    coeff 5 ((1 - X ^ 2) * (1 - X + X ^ 2 * C (Polynomial.X : Polynomial ℤ))) = 0 := by
  let S (i : ℕ) := 2 ≤ i
  let w (i : ℕ) := if i = 5 ∨ i = 6 then 1 else if i = 7 then 2 else 0
  have hw : ∀ i ≤ 7, pairCount S i = w i := by
    intro i hi
    interval_cases i <;> decide
  have step (n : ℕ) (hn : n ≤ 7) :=
    coeff_with_pairs S (by decide) n w fun i hi => hw i (hi.trans hn)
  have h0 : coeff 0 (arndtGF S) = 1 := by
    rw [step 0 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have h1 : coeff 1 (arndtGF S) = 0 := by
    rw [step 1 (by decide)]
    norm_num [S, w, Finset.sum_range_succ]
  have singleton (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 4) :
      coeff n (arndtGF S) = Polynomial.X := by
    interval_cases n <;> rw [step _ (by decide)] <;> norm_num [S, w, Finset.sum_range_succ]
  have h2 := singleton 2 (by decide) (by decide)
  have h3 := singleton 3 (by decide) (by decide)
  have h4 := singleton 4 (by decide) (by decide)
  have h5 : coeff 5 (arndtGF S) = Polynomial.X + Polynomial.X ^ 2 := by
    rw [step 5 (by decide)]
    norm_num [S, w, Finset.sum_range_succ, h0]
  refine ⟨h1, h2, h5, ?_, ?_, ?_⟩
  · change coeff 7 (arndtGF S) = _
    rw [step 7 (by decide)]
    norm_num [S, w, Finset.sum_range_succ, h0, h1, h2]
    ring
  · change coeff 5 (arndtGF S *
      (1 - X - X ^ 2 + X ^ 3 - X ^ 5 * C (Polynomial.X ^ 2))) = 0
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, ← mul_assoc, coeff_mul_C]
    norm_num [coeff_succ_mul_X, coeff_mul_X_pow', h0, h2, h3, h4, h5]
  · let Y := C (Polynomial.X : Polynomial ℤ)
    change coeff 5 ((1 - X ^ 2) * (1 - X + X ^ 2 * Y)) = 0
    rw [show (1 - X ^ 2) * (1 - X + X ^ 2 * Y) =
      1 - X + X ^ 2 * Y - X ^ 2 + X ^ 3 - X ^ 4 * Y by ring]
    norm_num [Y, map_sub, map_add, coeff_one, coeff_X, coeff_X_pow, coeff_mul_C]

example : arndtGF (fun i => 2 ≤ i) *
    (1 - X - X ^ 2 + X ^ 3 - X ^ 5 * C (Polynomial.X ^ 2)) =
    (1 - X ^ 2) * (1 - X + X ^ 2 * C Polynomial.X) :=
  arndtGF_ge_mul 2 (by decide)

-- At weight six the even alphabet admits the singleton (6) and the descending pair
-- (4,2); at weight four there is only the singleton (4). Compute the pair fibers
-- directly rather than using the cleared generating-function identity.
example : coeff 4 (arndtGF (fun i => i % 2 = 0)) = Polynomial.X ∧
    coeff 6 (arndtGF (fun i => i % 2 = 0)) = Polynomial.X + Polynomial.X ^ 2 := by
  let E (i : ℕ) := 0 < i ∧ i % 2 = 0
  let w (i : ℕ) := if i = 6 then 1 else 0
  have hw : ∀ i ≤ 6, pairCount E i = w i := by
    intro i hi
    interval_cases i <;> decide
  have step (n : ℕ) (hn : n ≤ 6) :=
    coeff_with_pairs E (by decide) n w fun i hi => hw i (hi.trans hn)
  have hpos (n : ℕ) : coeff n (arndtGF (fun i => i % 2 = 0)) = coeff n (arndtGF E) := by
    simp only [E, coeff_arndtGF, arndtCompositionCount_pos_and]
  have h0 : coeff 0 (arndtGF E) = 1 := by
    rw [step 0 (by decide)]
    norm_num [E, w, Finset.sum_range_succ]
  constructor
  · rw [hpos, step 4 (by decide)]
    norm_num [E, w, Finset.sum_range_succ]
  · rw [hpos, step 6 (by decide)]
    norm_num [E, w, Finset.sum_range_succ, h0]

-- The odd alphabet has neither a singleton nor a descending pair at weight two.
-- At weight four, (3,1) is the only contribution.
example : coeff 2 (arndtGF (fun i => i % 2 = 1)) = 0 ∧
    coeff 4 (arndtGF (fun i => i % 2 = 1)) = Polynomial.X ^ 2 := by
  let O (i : ℕ) := i % 2 = 1
  let w (i : ℕ) := if i = 4 then 1 else 0
  have hw : ∀ i ≤ 4, pairCount O i = w i := by
    intro i hi
    interval_cases i <;> decide
  have step (n : ℕ) (hn : n ≤ 4) :=
    coeff_with_pairs O (by decide) n w fun i hi => hw i (hi.trans hn)
  have h0 : coeff 0 (arndtGF O) = 1 := by
    rw [step 0 (by decide)]
    norm_num [O, w, Finset.sum_range_succ]
  constructor
  · rw [step 2 (by decide)]
    norm_num [O, w, Finset.sum_range_succ]
  · rw [step 4 (by decide)]
    norm_num [O, w, Finset.sum_range_succ, h0]

example : arndtGF (fun i => i % 2 = 0) *
    (1 - X ^ 2 - X ^ 4 + X ^ 6 * (1 - C (Polynomial.X ^ 2))) =
    (1 - X ^ 4) * (1 - X ^ 2 * (1 - C Polynomial.X)) := arndtGF_even_odd_mul.1

example : arndtGF (fun i => i % 2 = 1) *
    (1 - X ^ 2 + X ^ 6 - X ^ 4 * (1 + C (Polynomial.X ^ 2))) =
    (1 - X ^ 4) * (1 - X ^ 2 + X * C Polynomial.X) := arndtGF_even_odd_mul.2
