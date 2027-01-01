/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrderedHashChainProbeCost
import Mathlib.Tactic

/-! # Optimal order for successful chained lookups

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan analyzes a dictionary requiring no collisions on stored keys. The ordered chaining model and its exact inversion cost are derived here rather than attributed to that example. -/

open MathlibExt.Probability.OrderedHashChainProbeCost Finset
namespace OrderedHashChainProbeCostTest
-- For weights 5,3,1 and a single crowded bucket, the optimum work is 5+6+3=14.
-- Reversing priority costs 5*3+3*2+1=22. A collision-free table would have no penalty.
private def w : Fin 3 → ℝ := ![5,3,1]
example : work (fun _ : Unit ↦ 1) (fun _ _ ↦ ()) w (Equiv.refl _) = 14 ∧
    work (fun _ : Unit ↦ 1) (fun _ _ ↦ ()) w (Equiv.swap 0 2) = 22 := by
  have f : ∀ i : Fin 3, probes (Equiv.refl _) (fun _ ↦ ()) i = (![1,2,3] : Fin 3 → ℕ) i := by decide +kernel
  have g : ∀ i : Fin 3, probes (Equiv.swap 0 2) (fun _ ↦ ()) i = (![3,2,1] : Fin 3 → ℕ) i := by decide +kernel
  norm_num [work,w,Fin.sum_univ_succ,f,g]
end OrderedHashChainProbeCostTest
