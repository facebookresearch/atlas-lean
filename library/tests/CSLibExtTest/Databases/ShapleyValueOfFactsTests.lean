/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ShapleyValueOfFacts

/-! # Tests for the Shapley value of a database fact -/

open Cslib.Databases.ShapleyValueOfFacts MathlibExt.GameTheory.SimpleGame

-- The query "the database is nonempty" is monotone; with no exogenous facts and the endogenous
-- facts `0` and `1`, its game is simple and monotone.
example : IsSimple (factGame (booleanQueryValue fun D : Finset ℕ => D.Nonempty) ∅ {0, 1}) :=
  (factGame_booleanQueryValue_isSimple (fun _ _ h hD => hD.mono h) (by simp) (by simp)).1

-- The query "the database is empty" is not monotone: its single fact has Shapley value `-1`.
example : factShapleyValue (booleanQueryValue fun D : Finset ℕ => ∀ g ∈ D, ¬ True) ∅ {7}
    ⟨7, Finset.mem_singleton_self 7⟩ = -1 :=
  factShapleyValue_isEmpty (fun _ => True) trivial
