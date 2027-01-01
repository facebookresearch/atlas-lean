/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.ScalarPhaseLine
import Mathlib.Tactic.NormNum

/-! # Tests for scalar phase lines

Check the down arrow, equilibrium mark, and up arrow for the field `f(a) = a`.
-/

open MathlibExt.Analysis.ODE

example : scalarPhaseLine (I := Set.univ) Set.ordConnected_univ Subtype.val
    continuous_subtype_val ⟨-1, Set.mem_univ _⟩ = SignType.neg :=
  sign_neg (by norm_num)

example : scalarPhaseLine (I := Set.univ) Set.ordConnected_univ Subtype.val
    continuous_subtype_val ⟨0, Set.mem_univ _⟩ = SignType.zero :=
  sign_zero

example : scalarPhaseLine (I := Set.univ) Set.ordConnected_univ Subtype.val
    continuous_subtype_val ⟨1, Set.mem_univ _⟩ = SignType.pos :=
  sign_pos (by norm_num)
