/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EarlyRescanFrontier
import Mathlib.Tactic

open Finset

-- Three columns hold seven positions, with the top cell present in the first
-- column only. Count actual elapsed times for every uniform start; allowing
-- a second late outcome buys one more early finish, not another two.
private def scans (p : Fin 7 → Fin 7) :=
  ((univ.filter fun i : Fin 7 => i.val+(6-(p i).val)≤3).card,
   (univ.filter fun i : Fin 7 => 6 < i.val+(6-(p i).val)).card)

example :
    let a : Fin 7 → Fin 7 := ![3,1,2,6,4,5,0]; let b : Fin 7 → Fin 7 := ![3,4,2,6,1,5,0]
    Function.Bijective a ∧ Function.Bijective b ∧ scans a=(2,1) ∧ scans b=(3,2) := by
  decide
