/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.ShadowyWord
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Basic

open Cslib.Logic.FOL

-- Every letter except the opposite marker occurs at each position.
example : IsShadowy 0 1 (fun i : Fin 2 ↦ {a : ℕ | a ≠ 1 - i.val}) := by
  unfold IsShadowy
  decide

-- The second position carries both markers.
example : ¬ IsShadowy 0 1 (fun i : Fin 2 ↦ {0, i.val}) := by
  unfold IsShadowy
  decide

-- Alternation alone is not enough at odd length or length zero.
example : ¬ IsShadowy 0 1 (fun i : Fin 3 ↦ {i.val % 2}) := by
  unfold IsShadowy
  decide

example : ¬ IsShadowy 0 1 (fun _ : Fin 0 ↦ (∅ : Set ℕ)) := by
  unfold IsShadowy
  decide
