/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommaSequenceCommaTerminatingIffNoCycle

open MetaMathlibExt

-- The binary recurrence gives an infinite sequence from 1.
example : ∃ x, Relation.TransGen (commaReducedGraphEdge 2) x x := by
  by_contra h
  have ht := (commaTerminating_iff_no_cycle 2 (by decide)).mpr h 1 (by decide)
  let a : ℕ → ℕ := Nat.rec 0 (fun _ n => n + 2 * (n % 2) + 1)
  exact ht.2.2 ⟨a, by decide, by decide, rfl, fun _ _ => isCommaSucc_two_iff.mpr rfl⟩

-- Even a two-edge return forces an infinite sequence at some positive start.
example {b : ℕ} (hb : 2 ≤ b) {x y : ℕ × ℕ × ℕ}
    (h : commaReducedGraphEdge b x y) (g : commaReducedGraphEdge b y x) :
    ∃ v, 0 < v ∧ ∃ a, IsInfiniteCommaSeq b v a := by
  by_contra hn
  apply (commaTerminating_iff_no_cycle b hb).mp _ ⟨x, .tail (.single h) g⟩
  exact fun v hv => ⟨hb, hv, fun ha => hn ⟨v, hv, ha⟩⟩
