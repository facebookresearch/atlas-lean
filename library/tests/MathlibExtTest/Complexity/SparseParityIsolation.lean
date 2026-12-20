/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseParityIsolation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (F : Finset (Finset (Fin n))) (size : F.card = 3) (S : Finset (Fin n))
    (hs : S ∈ F) : ∃ y : BoolCube n, ∀ U ∈ F, cubeChi n U y = cubeChi n S y → U=S := by
  obtain ⟨v,h,_⟩ := sparse_parity_isolation (k := 1) F hs (by rw [size]; decide)
  exact ⟨v 0,fun U hU eq => h U hU (fun i => by simpa [Subsingleton.elim i 0] using eq)⟩
