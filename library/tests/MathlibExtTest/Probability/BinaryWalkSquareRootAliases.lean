/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinaryWalkSquareRootAliases
import Mathlib.Tactic

/-! # One-step aliases from binary walk squares

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transition matrix, pp. 35–36; §4.3, graph squaring and Lemma 4.30, p. 106. Vadhan squares a walk to alter its spectral expansion. Here the inverse problem is solved for general two-state stochastic rows, without assuming symmetry or regularity. -/

open MathlibExt.Probability.BinaryWalkSquareRootAliases
namespace BinaryWalkSquareRootAliasesTest
-- At a fair stationary law the one-step slopes +1/2 and -1/2 give the same two-step
-- observation. Neither one is the deterministic identity or swap.
example (x : ℝ) : step (1/4) (1/4) (step (1/4) (1/4) x)=
    step (3/4) (3/4) (step (3/4) (3/4) x) := by unfold step; ring
end BinaryWalkSquareRootAliasesTest
