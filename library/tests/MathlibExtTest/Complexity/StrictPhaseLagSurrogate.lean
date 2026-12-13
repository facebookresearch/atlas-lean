/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StrictPhaseLagSurrogate
import Mathlib.Tactic

open Finset

-- Start with one ticket in each phase and count every hidden path. Each
-- phase has sixteen outgoing tickets. Do not use a contrast or an eigenvalue.
private def emit (pure : Bool) (i : Bool) (w : ℕ × ℕ) : ℕ × ℕ :=
  let u := if pure then (if i then 5 else 11) else (if i then 4 else 12)
  let v := 16-u
  let d := if pure then 0 else 2
  (w.1*d+w.2*(v-d), w.1*(u-d)+w.2*d)
private def tally (pure : Bool) (k : ℕ) (i j : Bool) :=
  let init := emit pure i (1,1)
  let w := Nat.rec init (fun _ s =>
    let a := emit pure true s; let b := emit pure false s
    (a.1+b.1,a.2+b.2)) k
  let z := emit pure j w
  z.1+z.2
private def diff (k : ℕ) := ∑ i : Bool,∑ j : Bool,
  let a := tally false k i j; let b := tally true k i j
  (a-b)+(b-a)

example : diff 0=56 ∧ diff 1=128 ∧ diff 2=10240 ∧ diff 3=229376 := by decide
