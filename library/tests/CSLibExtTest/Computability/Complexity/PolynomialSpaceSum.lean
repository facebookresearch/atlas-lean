/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialSpaceSum

/-!
# Tests for comparisons of long sums in polynomial space

The test language compares the sum of the indices with the number of terms, for as many terms as
the input has bits: it accepts exactly the strings of length at least four. The empty sums on the
empty input and the tie on inputs of length three must reject.
-/

namespace Cslib.Complexity.PolynomialSpaceSum.Tests

open _root_.Turing Classes PolynomialEncoding

private def long (x : List Bool) : Bool :=
  decide (∑ _i ∈ Finset.range x.length, 1 < ∑ i ∈ Finset.range x.length, i)

private theorem long_mem : long ∈ PSPACE :=
  mem_PSPACE_of_sum_lt_sum (f := Prod.snd) (g := fun _ => 1) .length .snd (.const 1)
    fun _ => decide_eq_true_iff

example : ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S),
    tm.Computes [] [false] ∧ tm.Computes [true, true, true] [false] ∧
      tm.Computes [true, false, true, false] [true] := by
  obtain ⟨_, h⟩ := Set.mem_iUnion.mp long_mem
  obtain ⟨_, _, k, S, hS, tm, hd, _⟩ := Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mp h
  have hL (x : List Bool) : tm.Computes x [long x] := by
    convert hd x using 2
    by_cases hx : long x = true <;> simp [MultiTapeTM.indicator, langOf, hx]
  exact ⟨k, S, hS, tm, hL [], hL [true, true, true], hL [true, false, true, false]⟩

end Cslib.Complexity.PolynomialSpaceSum.Tests
