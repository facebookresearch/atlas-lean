/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MissingPooledQuotaTilt
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the 64 red/blue words and the pool/threshold lottery.
-- With equal quotas and unit pooled-to-unpooled odds, the same readings arise from a
-- different ticket bias with all three folded quotas represented.
example :
    let bin := fun (odds pooled : ℕ) (quota : ℕ → ℕ) (i : ℕ) => ∑ n : Fin 64,
      let red := ∑ j : Fin 6,if n.val.testBit j.val then 1 else 0
      if min red (6-red)=i then odds^red*(pooled+quota red) else 0
    let A := bin 1 1 (fun k => if k=3 then 1 else 0)
    let B := bin 2 8 (fun k => if k=1 then 124 else if k=2 then 90 else if k=3 then 57 else 0)
    ∀ j : Fin 4,B j.val=260*A j.val := by intro bin A B j; fin_cases j <;> decide
