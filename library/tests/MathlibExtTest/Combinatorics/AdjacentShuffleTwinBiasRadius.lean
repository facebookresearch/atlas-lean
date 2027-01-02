/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AdjacentShuffleTwinBiasRadius
import Mathlib.Tactic

/-! # What adjacent shuffle audits can hide at a duplicated record

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, *Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), 1–336, §2.5, Problem 2.2, p. 41. Vadhan asks about uniform finite choices in the randomized computation model. The local audits of an adjacent uniform swap and the duplicate-order stability problem are separate. -/

namespace AdjacentShuffleTwinBiasRadiusTest
open MathlibExt.Combinatorics.AdjacentShuffleTwinBiasRadius

example : ∃ S : Equiv.Perm (Fin 3) → ℝ, ∀ p, |S p| = 2 * |((p 2).val:ℝ)-(p 0).val| - 1 := by
  obtain ⟨S,_,h⟩ := (sharp (0 : Fin 3) 2 (by decide)).2
  exact ⟨S,h⟩

end AdjacentShuffleTwinBiasRadiusTest
