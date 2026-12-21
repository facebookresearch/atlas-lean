/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.LocalAdoptionBarriers
import Mathlib.Tactic

open MathlibExt.GameTheory.LocalAdoptionBarriers

example : Joined 4 (fun _ => False) (fun _ => False) 1 :=
  .left (by simp) .first
