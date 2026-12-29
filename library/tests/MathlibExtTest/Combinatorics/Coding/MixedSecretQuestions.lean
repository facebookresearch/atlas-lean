/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.MixedSecretQuestions
import Mathlib.Tactic

/-! # Noisy transcripts and ambiguous adaptive answers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §5.5, Problem 5.7, pp. 162–163, poses the two-secret problem. The
following finite transcripts check the noisy extension proved here, and the adaptive impossibility
formalized here from the three-secret majority argument of F. Chung, R. Graham and T. Leighton,
*Guessing secrets*, SODA 2001, extended abstract, §2 (not read; unverified).
-/

namespace MixedSecretQuestionsTest
open Coding.MixedSecretQuestions

private def a : Fin 5 → Bool := fun _ ↦ false
private def b : Fin 5 → Bool := ![true,true,true,false,false]
private def r : Fin 5 → Bool := ![true,false,false,true,false]

-- One of the two positions of agreement carries a contradictory bit. The three disagreements
-- split 1:2, so both distances increase by exactly one and the smaller distance is 2.
example : lies a b r = 1 ∧ hammingDist r a = 2 ∧ hammingDist r b = 3 := by decide +kernel

-- Even an enormous lie allowance cannot raise the worst smaller distance past three:
-- there are only two agreed slots on which a lie is possible.
example : (∀ z, min (hammingDist z a) (hammingDist z b) ≤ 3) ∧
    ∃ z, min (hammingDist z a) (hammingDist z b) = 3 := by
  have cap (z : Fin 5 → Bool) : lies a b z ≤ 9 := by
    exact (Finset.card_filter_le ..).trans (by decide)
  have hz := sharp_radius a b 9
  have h : hammingDist a b = 3 := by decide
  simp only [h] at hz
  obtain ⟨z,_,he⟩ := hz.2
  exact ⟨fun z ↦ hz.1 z (cap z),z,he⟩

example (T : Coding.MixedSecretQuestions.Tree (Fin 3))
    (hits : ∀ u v, u ≠ v → ∀ L, Possible u v T L → u ∈ L ∨ v ∈ L) :
    ∃ L, Possible 0 1 T L ∧ 2 ≤ L.card :=
  two_needed 0 1 2 (by decide) (by decide) (by decide) T hits

-- With five messages, the list of at most two is required to work for all feasible
-- explanations of the same table of 25 replies, including explanations using one name twice.
example (ans : Fin 5 × Fin 5 → Bool) : ∃ L : Finset (Fin 5), L.card ≤ 2 ∧
    ∀ x y, lies (membership x) (membership y) ans = 0 → x ∈ L ∨ y ∈ L := two_suffice ans

end MixedSecretQuestionsTest
