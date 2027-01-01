/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Assembly

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example : ∃ r : Fin 2 → ℕ, ∀ f : ℕ → ℕ,
    (∑ j, ∑ k ∈ Finset.range (j.val + 1), f (r j + k)) = ∑ k ∈ Finset.range 3, f (4 + k) := by
  simpa [Fin.sum_univ_two] using concatenate (fun j : Fin 2 => j.val + 1) Finset.univ 4
