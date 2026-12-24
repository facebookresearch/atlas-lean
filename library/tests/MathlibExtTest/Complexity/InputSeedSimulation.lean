/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.InputSeedSimulation
import Mathlib.Tactic.NormNum

/-!
# Marginal uniformity does not suffice when the tape comes from the input

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.5(3), p. 271, assumes *strong* pseudorandomness.
This finite example shows the necessity of testing the joint seed/tape comparison. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.Complexity.InputSeedSimulation Finset
open scoped BigOperators

namespace InputSeedSimulationTest

/-- **Perfect output-only fooling, but every simulated answer is wrong.** For a uniform
ternary seed take the identity tape map. The procedure outputs true if seed and tape are equal;
the target and independent reference always output false. On independent tapes each input has
error one third, versus error one on the generated tape. The joint comparison detects exactly
two thirds of a gap. This attains the finite simulation bound with a perfect reference.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.5, p. 271, distinguishes strong tests by exposing the
seed. The identity table is a finite diagnostic, not a stretching generator from the exercise. -/
theorem diagonal :
    let G := fun s : Fin 3 ↦ s
    let run := fun (x : Fin 3 × Unit) (r : Fin 3) ↦ decide (x.1 = r)
    let ref := fun (_ : Fin 3 × Unit) (_ : Unit) ↦ false
    let D := compareRuns run ref () ()
    (∀ test : Fin 3 → Bool, 𝔼 s, loss (test (G s)) false = 𝔼 r, loss (test r) false) ∧
      (∀ x, 𝔼 r, loss (run x r) false = 1 / 3) ∧
      𝔼 x, loss (simulate G run x) false = 1 ∧
      ∀ ε : ℝ, Strong G {D} ε ↔ 2 / 3 ≤ ε := by
  intro G run ref D
  have hf (s r : Fin 3) : loss (decide (s = r)) false = if s = r then 1 else 0 := by
    by_cases h : s = r <;> simp [loss, h]
  have hm (x : Fin 3 × Unit) : 𝔼 r, loss (run x r) false = 1 / 3 := by
    simp [run, hf]
  have hd (s r : Fin 3) : loss (D s r) false = loss (run (s, ()) r) false := by
    simp [D, compareRuns, ref]
  refine ⟨fun _ ↦ rfl, hm, ?_, ?_⟩
  · norm_num [Fintype.expect_eq_sum_div_card, simulate, G, run, loss]
  · intro ε; simp only [Strong, Set.mem_singleton_iff, forall_eq, hd, hm]
    norm_num [Fintype.expect_eq_sum_div_card, run, G, loss]

-- A tie in `vote` returns false: two copies with one true answer.
example : vote (fun (_ : Unit) (r : Bool) ↦ r) 2 () ![true, false] = false := by decide

-- A strict majority in `vote` returns true.
example : vote (fun (_ : Unit) (r : Bool) ↦ r) 3 () ![true, false, true] = true := by decide

-- `splitBits` puts the first `d` bits of the word in the prefix.
example : (splitBits 2 1 ![true, false, true]).1 = ![true, false] := by decide

-- ... and the remaining bits in the suffix.
example : (splitBits 2 1 ![true, false, false]).2 = ![false] := by decide

end InputSeedSimulationTest
