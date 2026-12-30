/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.ClassPairs
import Mathlib.Tactic.Linarith

/-!
# Only the diagonal remains for one support
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset

example {p T : ℕ} (h : splitMass p T ≤ 2) : splitMass p T ^ 2 ≤ 4 * correction := by
  have hF : ({∅} : Finset (Finset ℕ)) ⊆ (splitPrimes p T).powerset := by simp
  have hm : splitMass p T / 2 ≤ ∑ U ∈ ({∅} : Finset (Finset ℕ)), weight U := by
    simp [weight]
    linarith
  simpa [sum_filter] using class_pairs (fun _ => ()) hF hm
