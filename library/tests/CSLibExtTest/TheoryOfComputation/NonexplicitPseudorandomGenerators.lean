/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.NonexplicitPseudorandomGenerators

/-!
# Tests for non-explicit pseudorandom generators

`CSLibExtTest.TheoryOfComputation.NonexplicitPseudorandomGenerators.fools_two_circuits` applies
`Cslib.Complexity.exists_nonexplicit_prg` with three output bits, a positive circuit bound of
three gates, and error one quarter.
`CSLibExtTest.TheoryOfComputation.NonexplicitPseudorandomGenerators.firstCircuit` and
`CSLibExtTest.TheoryOfComputation.NonexplicitPseudorandomGenerators.secondCircuit` are the
concrete one-gate and two-gate circuits. It derives simultaneous bounds for a NAND of two distinct
inputs and for a second NAND that combines that gate's output with the third input.

## Main results

* `CSLibExtTest.TheoryOfComputation.NonexplicitPseudorandomGenerators.fools_two_circuits`:
  one generator fools both concrete circuits.

## References

B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Definition 20.9, p. 571, and Lemma 20.12, p. 577 (not read; unverified).
-/

@[expose] public section

namespace CSLibExtTest.TheoryOfComputation.NonexplicitPseudorandomGenerators

open scoped BigOperators
open Cslib.Crypto.HQC (NANDCircuit)

private def firstCircuit : NANDCircuit 3 1 where
  gates := [(0, 1)]
  acyclic := by
    intro i hi
    have h : i = 0 := by simpa using hi
    subst i
    norm_num
  output := fun _ => ⟨3, by norm_num⟩

private def secondCircuit : NANDCircuit 3 1 where
  gates := [(0, 1), (3, 2)]
  acyclic := by
    intro i hi
    have h : i < 2 := by simpa using hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl <;> norm_num
  output := fun _ => ⟨4, by norm_num⟩

public theorem fools_two_circuits :
    ∃ (ℓ : ℕ) (G : (Fin ℓ → Bool) → Fin 3 → Bool), 0 < ℓ ∧
      |(𝔼 s : Fin ℓ → Bool, if !(G s 0 && G s 1) then (1 : ℝ) else 0) -
        (𝔼 r : Fin 3 → Bool, if !(r 0 && r 1) then (1 : ℝ) else 0)| < 1 / 4 ∧
      |(𝔼 s : Fin ℓ → Bool, if !(!(G s 0 && G s 1) && G s 2) then (1 : ℝ) else 0) -
        (𝔼 r : Fin 3 → Bool, if !(!(r 0 && r 1) && r 2) then (1 : ℝ) else 0)| < 1 / 4 := by
  obtain ⟨C, _, hC⟩ := Cslib.Complexity.exists_nonexplicit_prg
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max 0 (C * (Real.logb 2 3 + Real.logb 2 (1 / (1 / 4)))))
  have hpos : 0 < ℓ := by
    have h : (0 : ℝ) < ℓ := lt_of_le_of_lt (le_max_left _ _) hℓ
    exact_mod_cast h
  have hseed : C * (Real.logb 2 3 + Real.logb 2 (1 / (1 / 4))) < ℓ :=
    lt_of_le_of_lt (le_max_right _ _) hℓ
  obtain ⟨G, hG⟩ := hC 3 ℓ 3 (1 / 4) (by norm_num) (by norm_num) (by norm_num) hseed
  refine ⟨ℓ, G, hpos, ?_, ?_⟩
  · simpa [firstCircuit, NANDCircuit.eval, List.ofFn_succ] using
      hG firstCircuit (by norm_num [firstCircuit])
  · simpa [secondCircuit, NANDCircuit.eval, List.ofFn_succ] using
      hG secondCircuit (by norm_num [secondCircuit])

end CSLibExtTest.TheoryOfComputation.NonexplicitPseudorandomGenerators

end
