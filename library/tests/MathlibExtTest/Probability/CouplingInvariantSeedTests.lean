/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CouplingInvariantSeedTests
import Mathlib.Tactic

/-! # Dependence invariance for a two-input seed test

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.1.3, Definition 6.13, p. 176. Vadhan defines extraction and distance for random inputs. This classification varies the joint law while fixing its two marginals and does not assert an extractor construction. -/

open MathlibExt.Probability.CouplingInvariantSeedTests Finset
open InformationTheory.FixedMarginalGuessing (Couples)
namespace CouplingInvariantSeedTestsTest
-- Uniform marginal bits can be identical or opposite. Equality testing then has mean one
-- or zero, whereas the row-only test has the same mean in both experiments.
private noncomputable def D (i j : Bool) : ℝ := if i=j then 1/2 else 0
private noncomputable def A (i j : Bool) : ℝ := if i=j then 0 else 1/2
example : Couples (fun _ ↦ 1/2) (fun _ ↦ 1/2) D ∧ Couples (fun _ ↦ 1/2) (fun _ ↦ 1/2) A := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> norm_num [Bool.forall_bool,D,A,Fintype.sum_bool]
example : value D (fun i j ↦ if i=j then 1 else 0) = 1 ∧
    value A (fun i j ↦ if i=j then 1 else 0) = 0 := by norm_num [value,D,A,Fintype.sum_bool]
end CouplingInvariantSeedTestsTest
