/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BottomRankUpdateSignatures
import Mathlib.Tactic

/-! # Updates of a random-priority sample

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§2.3.1, Problem 2.23 and Algorithm 2.24, p. 24, estimate an oracle average by sampling;
§3.5.3, p. 67, assigns table addresses with a random hash function. The permutation model
and the counts of its update histories are proved here.
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf> -/

open MathlibExt.Probability.BottomRankUpdateSignatures
namespace BottomRankUpdateSignaturesTest
-- The first arrival always enters at positive capacity and never qualifies at cutoff zero.
example (s : Equiv.Perm (Fin 1)) : history (fun _ ↦ 1) 1 s 0=true ∧
    history (fun _ ↦ 0) 1 s 0=false := by simp [history]
end BottomRankUpdateSignaturesTest
