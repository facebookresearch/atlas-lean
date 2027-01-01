/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Combinatorics.Words.MutualCircularSubsequences

/-! # Tests for conjugacy of mutually embedded circular words -/

open MetaMathlibExt

example : ∃ u v : List (Fin 0), [] = u ++ v ∧ [] = v ++ u :=
  conjugate_of_mutual_rotate_sublist ⟨3, by simp⟩ ⟨5, by simp⟩

example : ∃ u v : List (Fin 2), [0, 0, 1] = u ++ v ∧ [1, 0, 0] = v ++ u :=
  conjugate_of_mutual_rotate_sublist ⟨5, by decide⟩ ⟨1, by decide⟩

#print axioms MetaMathlibExt.conjugate_of_mutual_rotate_sublist
