/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Decidability.Reductions
public import Mathlib.Data.Nat.Prime.Defs
import CSLibExt.Computability.Languages.PumpingLemma
import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

namespace Cslib.Language

open Cslib.Decidability (unaryLang)

/-- **Unary primes are not regular.** Over a one-letter alphabet, the language consisting
of the words of prime length is not regular. Neither the empty word nor the word of length
one belongs to it.

Source: J. Erickson, [*Models of
Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
December 28, 2018 edition, Lecture 3, §3.8.2, Lemma 3.9, pp. 15–16. -/
theorem not_isRegular_unaryPrimes : ¬ (unaryLang {m | Nat.Prime m}).IsRegular := by
  apply not_isRegular_of_fixed_pump
  intro n
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  refine ⟨List.replicate p (), ?_, by simpa using hnp, p + 1, ?_⟩
  · change (List.replicate p ()).length.Prime
    simpa using hp
  intro x y z hsplit _ hy hmem
  have hlen := congrArg List.length hsplit
  simp only [List.length_replicate, List.length_append] at hlen
  have hcopies (k : ℕ) : (List.replicate k y).flatten.length = k * y.length := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  have hnew : (pump x y z (p + 1)).length = p * (y.length + 1) := by
    simp only [pump, List.length_append, hcopies, Nat.succ_mul, Nat.mul_succ]
    omega
  change (pump x y z (p + 1)).length.Prime at hmem
  rw [hnew] at hmem
  have hdiv := hmem.eq_one_or_self_of_dvd p (dvd_mul_right _ _)
  have hlt : p < p * (y.length + 1) := by
    have hypos := List.length_pos_iff.mpr hy
    exact lt_of_eq_of_lt (Nat.mul_one p).symm (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)
  exact hdiv.elim hp.ne_one (Nat.ne_of_lt hlt)

end Cslib.Language
