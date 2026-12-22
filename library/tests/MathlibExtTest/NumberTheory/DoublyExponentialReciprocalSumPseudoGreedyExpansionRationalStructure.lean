/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DoublyExponentialReciprocalSumPseudoGreedyExpansionRationalStructure
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for rational pseudo-greedy structure

Applications of `MetaMathlibExt.pseudoGreedyExpansion_rational_structure` to the
unreduced fractions `4 / 2` and `6 / 2` check a rounding tie and a positive gap.
Further consequences check successor bounds, the integer recurrence, congruences,
and both asymptotic bounds for the gap numerators.

Reference: Junnosuke Koizumi, *Irrationality of the Reciprocal Sum of Doubly
Exponential Sequences*, INTEGERS 26 (2026), Article A28 (arXiv:2504.05933).
-/

open MetaMathlibExt Filter

namespace MathlibExtTest.NumberTheory
namespace DoublyExponentialReciprocalSumPseudoGreedyExpansionRationalStructure

example : ∃ c : ℕ → ℕ, ∃ e : ℕ → ℤ,
    c 0 = 4 ∧ e 0 = -2 ∧ c 1 = 6 := by
  obtain ⟨c, e, hrep, hrec, _, _⟩ :=
    pseudoGreedyExpansion_rational_structure (p := 4) (q := 2) (by norm_num) (by norm_num)
  have hx := (hrep 0).2.1
  have hg := (hrep 0).2.2
  norm_num [pseudoGreedyRemainder] at hx
  have hc : c 0 = 4 := by exact_mod_cast (by linarith [hx] : (c 0 : ℝ) = 4)
  have ha : pseudoGreedyExpansion 2 0 = 2 := by
    rw [pseudoGreedyExpansion, pseudoGreedyRemainder, Int.floor_eq_iff]
    norm_num
  norm_num [pseudoGreedyGap, pseudoGreedyRemainder, ha, hc] at hg
  have he : e 0 = -2 := by exact_mod_cast (by linarith [hg] : (e 0 : ℝ) = -2)
  have hs := (hrec 0).2.2.2.2.1
  norm_num [hc, he] at hs
  exact ⟨c, e, hc, he, by exact_mod_cast hs⟩

example : ∃ c : ℕ → ℕ, ∃ e : ℕ → ℤ,
    c 0 = 6 ∧ e 0 = 2 ∧ c 1 = 4 ∧
      ∀ n, (c n : ℝ) / 2 < c (n + 1) ∧ (c (n + 1) : ℝ) ≤ 1.5 * c n := by
  obtain ⟨c, e, hrep, hrec, _, _⟩ :=
    pseudoGreedyExpansion_rational_structure (p := 6) (q := 2) (by norm_num) (by norm_num)
  have hx := (hrep 0).2.1
  have hg := (hrep 0).2.2
  norm_num [pseudoGreedyRemainder] at hx
  have hc : c 0 = 6 := by exact_mod_cast (by linarith [hx] : (c 0 : ℝ) = 6)
  have ha : pseudoGreedyExpansion 3 0 = 1 := by
    rw [pseudoGreedyExpansion, pseudoGreedyRemainder, Int.floor_eq_iff]
    norm_num
  norm_num [pseudoGreedyGap, pseudoGreedyRemainder, ha, hc] at hg
  have he : e 0 = 2 := by exact_mod_cast (by linarith [hg] : (e 0 : ℝ) = 2)
  have hs := (hrec 0).2.2.2.2.1
  norm_num [hc, he] at hs
  refine ⟨c, e, hc, he, by exact_mod_cast hs, fun n => ?_⟩
  have hlow := (hrec n).2.1
  have hupp := (hrec n).2.2.1
  have hnext : (c (n + 1) : ℝ) = c n - e n := by
    exact_mod_cast (hrec n).2.2.2.2.1
  constructor <;> linarith

example :
    let a := pseudoGreedyExpansion (2 : ℝ)
    let d : ℕ → ℤ := fun n => 2 * ∏ k ∈ Finset.range n, a k
    ∃ (c : ℕ → ℕ) (e : ℕ → ℤ),
      (∀ n, (c (n + 1) : ℤ) = (c n : ℤ) * a n - d n ∧
        (c (n + 1) : ℤ) ≡ -d n [ZMOD c n]) ∧
      d 1 = 4 ∧
      (fun n => (e n : ℝ)) =O[atTop]
        (fun n => (∏ k ∈ Finset.range n, (a k : ℝ)) / a n) ∧
      (fun n => (e n : ℝ)) =O[atTop] (fun n => (1.5 : ℝ) ^ n) := by
  let a := pseudoGreedyExpansion (2 : ℝ)
  let d : ℕ → ℤ := fun n => 2 * ∏ k ∈ Finset.range n, a k
  obtain ⟨c, e, hrep, hrec, hprod, hgeom⟩ :=
    pseudoGreedyExpansion_rational_structure (p := 4) (q := 2) (by norm_num) (by norm_num)
  have hrec' (n) : e n ≡ d n [ZMOD c n] ∧ -(c n : ℝ) / 2 ≤ e n ∧
      (e n : ℝ) < c n / 2 ∧ (a n : ℝ) = ((d n : ℝ) - e n) / c n + 1 ∧
      (c (n + 1) : ℤ) = c n - e n ∧ d (n + 1) = d n * a n := by
    simpa only [a, d, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using hrec n
  have heO : (fun n => (e n : ℝ)) =O[atTop] (fun n => (c n : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    apply Filter.Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (c n : ℝ) from Nat.cast_nonneg (c n)), one_mul, abs_le]
    have hlow := (hrec' n).2.1
    have hupp := (hrec' n).2.2.1
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (c n)]
  refine ⟨c, e, fun n => ?_, ?_, ?_, heO.trans hgeom⟩
  · have hcpos : 0 < (c n : ℝ) := by exact_mod_cast (hrep n).1
    have hexp := (hrec' n).2.2.2.1
    have halg : (c n : ℤ) * a n = d n - e n + c n := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      have hm := (eq_div_iff hcpos.ne').mp (by linarith [hexp] :
        (a n : ℝ) - 1 = ((d n : ℝ) - e n) / c n)
      nlinarith [hm]
    constructor
    · rw [(hrec' n).2.2.2.2.1, halg]
      ring
    · apply Int.modEq_iff_dvd.mpr
      obtain ⟨t, ht⟩ := (hrec' n).1.dvd
      refine ⟨-(t + 1), ?_⟩
      rw [(hrec' n).2.2.2.2.1]
      calc
        -d n - ((c n : ℤ) - e n) = -(d n - e n) - c n := by ring
        _ = -((c n : ℤ) * t) - c n := by rw [ht]
        _ = (c n : ℤ) * -(t + 1) := by ring
  · have ha : a 0 = 2 := by
      change pseudoGreedyExpansion 2 0 = 2
      rw [pseudoGreedyExpansion, pseudoGreedyRemainder, Int.floor_eq_iff]
      norm_num
    have hd0 : d 0 = 2 := by simp [d]
    simpa only [zero_add, hd0, ha, show (2 : ℤ) * 2 = 4 by norm_num] using (hrec' 0).2.2.2.2.2
  · have hcO : (fun n => (c n : ℝ)) =O[atTop]
        (fun n => (∏ k ∈ Finset.range n, (a k : ℝ)) / a n) := by
      simpa only [a, Nat.cast_ofNat, show (4 : ℝ) / 2 = 2 by norm_num] using hprod
    exact heO.trans hcO

end DoublyExponentialReciprocalSumPseudoGreedyExpansionRationalStructure
end MathlibExtTest.NumberTheory
