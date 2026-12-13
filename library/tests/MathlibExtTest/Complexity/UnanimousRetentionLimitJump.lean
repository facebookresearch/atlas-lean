/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnanimousRetentionLimitJump
import Mathlib.Tactic

open Finset

-- Sum the actual orders of three draws from six tickets (3, 2, 1 by name).
-- The unanimous case is tallied separately from the accepted doublets.
private def tickets : Fin 3 → ℕ := ![3,2,1]
private def tally (keep : Bool) (name : Fin 3) :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    let c := (if i=name then 1 else 0)+(if j=name then 1 else 0)+(if k=name then 1 else 0)
    if c=2 ∨ (c=3 ∧ keep) then tickets i*tickets j*tickets k else 0

example :
    let dry := tally false; let wet := tally true
    dry 0=81 ∧ dry 1=48 ∧ dry 2=15 ∧ dry 0-dry 1=dry 1-dry 2 ∧
      wet 0=108 ∧ wet 1=56 ∧ wet 2=16 ∧ wet 1-wet 2<wet 0-wet 1 := by decide
