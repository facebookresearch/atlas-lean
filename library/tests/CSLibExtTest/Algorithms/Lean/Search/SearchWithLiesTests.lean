/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Search.SearchWithLies
public import CSLibExt.Coding.Hamming74
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for search with lies

* No lie: a questioning that finds one of $n$ numbers with $q$ questions has $n \le 2^q$.
* Two numbers and one lie: two questions never suffice, and the repetition code of length $3$ finds
  the number with $3$ questions.
* The Hamming $(7, 4)$ code finds one of $16$ numbers with $7$ questions and one lie, and $16 \cdot
  (1 + 7) = 2^7$.
* One million numbers and one lie need at least $25$ questions.
-/

namespace CSLibExtTest.Algorithms.Lean.SearchWithLies

open Finset Cslib.Algorithms.Lean.SearchWithLies

/-- **Without lies, a questioning that finds one of $n$ numbers with $q$ questions has
$n \le 2^q$.** -/
example {n q : ℕ} {S : Questioning n q} (h : S.Finds 0) : n ≤ 2 ^ q := by
  simpa using S.card_mul_sum_choose_le h

/-- **Two numbers and one lie: two questions never suffice.** -/
example (S : Questioning 2 2) : ¬ S.Finds 1 := by
  intro h
  have := S.card_mul_sum_choose_le h
  simp [sum_range_succ] at this

-- The repetition code of length `3`.
private def repetition (x : Fin 2) (_ : Fin 3) : Bool := decide (x = 1)

/-- **Two numbers and one lie: the repetition code of length $3$ finds the number with $3$
questions.** -/
example : (ofCode repetition).Finds 1 :=
  finds_ofCode fun x y hxy => by
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide

-- The Hamming (7, 4) code, with the `16` messages numbered and its letters read as Booleans.
private noncomputable def hamming (x : Fin 16) (i : Fin 7) : Bool :=
  decide (Cslib.CodingTheory.Hamming74.encode
    ((Fintype.equivFinOfCardEq (by simp) : (Fin 4 → ZMod 2) ≃ Fin 16).symm x) i = 1)

/-- **The Hamming $(7, 4)$ code finds one of $16$ numbers with $7$ questions and one lie.** -/
example : (ofCode hamming).Finds 1 := by
  refine finds_ofCode fun x y hxy => ?_
  set e : (Fin 4 → ZMod 2) ≃ Fin 16 := Fintype.equivFinOfCardEq (by simp)
  have hne : Cslib.CodingTheory.Hamming74.encode (e.symm x) ≠
      Cslib.CodingTheory.Hamming74.encode (e.symm y) :=
    fun h => hxy (e.symm.injective (Cslib.CodingTheory.Hamming74.encode_injective h))
  have hmin := Cslib.CodingTheory.LinearCode.minDist_le
    (Cslib.CodingTheory.Hamming74.encode_mem_code (e.symm x))
    (Cslib.CodingTheory.Hamming74.encode_mem_code (e.symm y)) hne
  rw [Cslib.CodingTheory.Hamming74.minDist_code] at hmin
  have hinj : ∀ _ : Fin 7, Function.Injective fun z : ZMod 2 => decide (z = 1) := by
    intro _
    decide
  have hcomp := hammingDist_comp (fun _ (z : ZMod 2) => decide (z = 1)) hinj
    (x := Cslib.CodingTheory.Hamming74.encode (e.symm x))
    (y := Cslib.CodingTheory.Hamming74.encode (e.symm y))
  change 2 * 1 + 1 ≤ hammingDist (fun i => decide (Cslib.CodingTheory.Hamming74.encode
    (e.symm x) i = 1)) (fun i => decide (Cslib.CodingTheory.Hamming74.encode (e.symm y) i = 1))
  rw [hcomp]
  exact_mod_cast hmin

/-- **The Hamming $(7, 4)$ code meets the bound with equality: $16 \cdot (1 + 7) = 2^7$.** -/
example : 16 * ∑ i ∈ range (1 + 1), (7 : ℕ).choose i = 2 ^ 7 := by
  simp [sum_range_succ]

/-- **One million numbers and one lie need at least $25$ questions.** -/
example {q : ℕ} {S : Questioning (10 ^ 6) q} (h : S.Finds 1) : 25 ≤ q := by
  have hb := S.card_mul_sum_choose_le h
  simp only [sum_range_succ, range_one, sum_singleton, Nat.choose_zero_right,
    Nat.choose_one_right] at hb
  by_contra hq
  push Not at hq
  interval_cases q <;> norm_num at hb

end CSLibExtTest.Algorithms.Lean.SearchWithLies
