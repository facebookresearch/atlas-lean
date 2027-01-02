/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.MultisetExtension
import Mathlib.Tactic

/-! # The multiset extension of a relation

Tests: the example over the natural numbers with `>`, the empty multiset, removal without
replacement, a reflexive relation, and the comparison with the Dershowitz–Manna ordering.

Source: [U. Waldmann, *Automated Reasoning* (Section 1.4, pp. 8–9)][waldmann2019ar1]
(not read; unverified). -/

namespace MultisetExtensionTest

open Relation

-- Over `(ℕ, >)`, `{5, 3, 1, 1}` is above `{4, 3, 3, 1}`: replace `5` and one `1` by `4` and `3`.
example : MultisetExtension (· > ·) ({5, 3, 1, 1} : Multiset ℕ) {4, 3, 3, 1} :=
  ⟨{5, 1}, {4, 3}, by decide, by decide, by decide,
    fun y hy => ⟨5, by simp, by simp at hy; omega⟩⟩

-- The empty multiset is above no multiset.
example {α : Type*} [DecidableEq α] (r : α → α → Prop) (S : Multiset α) :
    ¬ MultisetExtension r 0 S := by
  rintro ⟨X, Y, hX, hX0, -, -⟩
  exact hX (Multiset.le_zero.mp hX0)

-- Removing a nonempty part without replacing it gives a multiset below, for every relation.
example {α : Type*} [DecidableEq α] (r : α → α → Prop) {S X : Multiset α} (hX : X ≠ 0)
    (hXS : X ≤ S) : MultisetExtension r S (S - X) :=
  ⟨X, 0, hX, hXS, by simp, by simp⟩

-- A reflexive relation puts every nonempty multiset above itself.
example {α : Type*} [DecidableEq α] (r : α → α → Prop) (hr : ∀ a, r a a) (a : α) :
    MultisetExtension r {a} {a} :=
  ⟨{a}, {a}, by simp, le_rfl, by simp, by simpa using hr a⟩

-- For a preorder, the extension of `>` is the Dershowitz–Manna ordering in the other direction.
example : Multiset.IsDershowitzMannaLT ({4, 3, 3, 1} : Multiset ℕ) {5, 3, 1, 1} :=
  multisetExtension_gt_iff_isDershowitzMannaLT.mp
    ⟨{5, 1}, {4, 3}, by decide, by decide, by decide,
      fun y hy => ⟨5, by simp, by simp at hy; omega⟩⟩

end MultisetExtensionTest
