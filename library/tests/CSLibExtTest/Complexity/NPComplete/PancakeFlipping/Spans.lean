/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Spans

/-!
# Prefix reversals with nonuniform spans

Reversing three tokens crosses a two-element context. The receiver tests
specialize the closed and open tables to arbitrary nonempty contexts and
arbitrary suffixes. The first fork arm gives a win under the arm rules and
a winning continuation.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private def sample : Spans :=
  ⟨0, [17, 16], [34, 31, 12], [46], by decide, by decide, by decide, by decide⟩

example : sample.expand ([8, 20, 1].reverse.map Spans.turn) = [1, 16, 17, 8] := by
  rw [sample.mirror]
  rfl

example (c : Spans) (s : List ℕ) : ¬ Wins (c.expand (7 :: 20 :: Spans.closed) ++ s) :=
  c.test_closed s

example (c : Spans) (s : List ℕ)
    (h : Wins (c.expand (20 :: List.range' 1 12) ++ s)) :
    Wins (c.expand (7 :: 20 :: Spans.opened) ++ s) :=
  (c.enter_test s).mpr h

example (c : Spans) (s : List ℕ) (R : ℕ → List ℕ → Prop)
    (h : c.Rules s [22, 24] false true R) (u : List ℕ) (ha : R 22 u)
    (hw : Wins (c.expand (20 :: Spans.afterA) ++ u)) :
    Wins (c.expand (8 :: 20 :: Spans.fork) ++ s) :=
  (c.choose h).mpr (Or.inl ⟨u, ha, hw⟩)
