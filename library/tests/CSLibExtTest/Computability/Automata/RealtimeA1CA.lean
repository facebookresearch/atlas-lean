/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.RealtimeA1CA
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic

open Cslib.RealtimeA1CAWanted

-- The first step on `⊣` changes state. Only the second step branches, and exactly
-- one of its two children accepts.
private def branch (k : StateKind) : RealtimeA1CA Bool Bool where
  kind s := if s then k else .ex
  init := false
  accept := true
  trans
    | s, .marker .left, _ => {(s, .zero)}
    | false, .marker .right, _ => {(true, .zero)}
    | true, .marker .right, _ => {(false, .zero), (true, .zero)}
    | _, .sym _, _ => ∅

example : a1ca_accepts (branch .ex) [] := by
  simp [a1ca_accepts, extendInput, branch]

example : ¬ a1ca_accepts (branch .univ) [] := by
  simp [a1ca_accepts, extendInput, branch]

-- On `⊢ true ⊣`, the counter follows 0, -1, 0, 1, 1, 0, 1. Each symbol
-- needs two steps, and the accepting leaf need not have counter zero.
private def marked : RealtimeA1CA Bool Bool where
  kind _ := .univ
  init := false
  accept := true
  trans
    | false, .marker .left, .zero => {(false, .dec)}
    | false, .marker .left, .nonzero => {(true, .inc)}
    | true, .sym true, .zero => {(true, .inc)}
    | true, .sym true, .nonzero => {(false, .zero)}
    | false, .marker .right, .nonzero => {(false, .dec)}
    | false, .marker .right, .zero => {(true, .inc)}
    | _, _, _ => ∅

example : a1ca_accepts marked [true] := by
  simp [a1ca_accepts, extendInput, marked, counterTest, CounterIncr.toInt]

-- Stuck in the accepting state before finishing `⊣`: not a universal success.
example : ¬ a1ca_accepts marked [] := by
  simp [a1ca_accepts, extendInput, marked, counterTest, CounterIncr.toInt]
