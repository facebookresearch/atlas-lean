/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.DraftTurnTransferObject
import Mathlib.Tactic

open MathlibExt.GameTheory.DraftTurnTransferObject

example : basket (fun _ _ => 0) [true] ({0}:Finset ℕ)={0} := by simp [basket]
