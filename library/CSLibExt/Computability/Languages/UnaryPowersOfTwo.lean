/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.Reductions
import CSLibExt.Computability.Languages.PumpingLemma

@[expose] public section

namespace Cslib.Language

open Cslib.Decidability (unaryLang)

/-- **Unary powers of two are not regular.** No finite automaton over a one-letter alphabet
recognizes exactly the words of length $2^k$ for $k\ge 0$. In particular length one is
included and the empty word is not.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
December 28, 2018 edition, Lecture 3, §3.8.2, Lemma 3.8, p. 15. -/
theorem not_isRegular_unaryPowersOfTwo :
    ¬ (unaryLang {m | ∃ k : ℕ, m = 2 ^ k}).IsRegular := by
  apply not_isRegular_of_fixed_pump
  intro n
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨List.replicate (2 ^ n) (), ⟨n, List.length_replicate⟩, by simpa using hn.le, 2, ?_⟩
  intro x y z hsplit hbound hy hmem
  obtain ⟨k, hk⟩ := hmem
  have hlen := congrArg List.length hsplit
  simp only [List.length_replicate, List.length_append] at hlen
  change (pump x y z 2).length = 2 ^ k at hk
  simp [pump, List.replicate_succ] at hk
  have hypos := List.length_pos_iff.mpr hy
  -- Repeating the block once more lands strictly between consecutive powers of two.
  have hlo : (2 : ℕ) ^ n < 2 ^ k := by omega
  have hhi : (2 : ℕ) ^ k < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhi
  omega

end Cslib.Language
