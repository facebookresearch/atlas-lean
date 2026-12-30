/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1026HananiPartitionHolds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Hanani's partition bound

The corollaries exercise monotonicity, disjointness, coverage, and the numerical bound.
-/

open Filter
open MathlibExt.Combinatorics.ErdosProblem1026Wanted

example : ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x →
    ∃ (m : ℕ) (I : Fin m → Finset (Fin n)),
      (∀ j, MonotoneOn x ↑(I j) ∨ AntitoneOn x ↑(I j)) ∧
      (Pairwise fun j k => Disjoint (I j) (I k)) ∧
      (∀ i, ∃! j, i ∈ I j) ∧
      (m : ℝ) ≤ (Real.sqrt 2 + 1) * Real.sqrt (n : ℝ) := by
  filter_upwards [hananiPartition_holds 1 zero_lt_one] with n hn
  intro x hx
  obtain ⟨m, I, hm, hd, hu, hb⟩ := hn x hx
  refine ⟨m, I, hm, hd, ?_, hb⟩
  intro i
  have hi : i ∈ (Finset.univ : Finset (Fin m)).biUnion I := by rw [hu]; simp
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
  refine ⟨j, hj, ?_⟩
  intro k hk
  by_contra hkj
  exact Finset.disjoint_left.mp (hd hkj) hk hj

-- Both directions occur on blocks of two elements in an injective, nonmonotone sequence.
example :
    let x : Fin 4 → ℝ := ![1, 4, 3, 2]
    Function.Injective x ∧ ∃ I : Fin 2 → Finset (Fin 4),
      MonotoneOn x ↑(I 0) ∧ AntitoneOn x ↑(I 1) ∧
      (∀ j, (I j).card = 2) ∧
      (Pairwise fun j k => Disjoint (I j) (I k)) ∧
      (Finset.univ : Finset (Fin 2)).biUnion I = Finset.univ ∧
      (2 : ℝ) ≤ (Real.sqrt 2 + 1) * Real.sqrt (4 : ℝ) := by
  dsimp only
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at *
  · let I : Fin 2 → Finset (Fin 4) := fun j => if j = 0 then {0, 1} else {2, 3}
    refine ⟨I, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi k hk hik
      fin_cases i <;> fin_cases k <;> norm_num [I] at *
    · intro i hi k hk hik
      fin_cases i <;> fin_cases k <;> norm_num [I] at *
    · intro j
      fin_cases j <;> decide
    · intro j k hjk
      fin_cases j <;> fin_cases k <;> simp_all [I]
    · decide
    · have h4 : Real.sqrt (4 : ℝ) = 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 4 by norm_num), Real.sqrt_nonneg (4 : ℝ)]
      rw [h4]
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
