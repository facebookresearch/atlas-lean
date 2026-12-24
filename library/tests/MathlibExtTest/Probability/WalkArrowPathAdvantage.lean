/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkArrowPathAdvantage
import Mathlib.Tactic

/-! # Direction advantage for a walk trajectory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite graph walks and transitions, pp. 35–36; §6.1.1, Definition 6.2, p. 169. Vadhan describes transition matrices and statistical distance. Forgetting the newest state cannot increase the distance: this is an instance of Lemma 6.3(5), p. 169, read through Lemma 6.3(7), which relates statistical difference to half the $\ell_1$ distance. -/

open MathlibExt.Probability.WalkArrowPathAdvantage
namespace WalkArrowPathAdvantageTest
-- A deterministic forward three-cycle gives the ordered edge 0 to 1 positive mass;
-- the backward three-cycle gives it none. The orientation is already visible in one edge.
private def p (i j : Fin 3) : ℝ := if j=i+1 then 1 else 0
example : path (fun _ ↦ 1/3) p 1 1 (fun _ ↦ 0)=1/3 ∧
    path (fun _ ↦ 1/3) (fun i j ↦ p j i) 1 1 (fun _ ↦ 0)=0 := by norm_num [path,p]
end WalkArrowPathAdvantageTest
