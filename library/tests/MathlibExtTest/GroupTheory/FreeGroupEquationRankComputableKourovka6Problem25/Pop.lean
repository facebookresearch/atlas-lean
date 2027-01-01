/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Pop
import Mathlib.Data.ZMod.Basic

namespace MathlibExt.GroupTheory.WordCompression

private def ends : Ends ℕ Bool where
  tip _ i := if i then some (2, true) else some (3, false)
  keep v := v

private def size : Index Bool → ℕ
  | none => 1
  | some (_, true) => 2
  | some (_, false) => 1

private def val (_ : Bool) : Word ℕ := [(7, true), (7, false), (8, false)]

example : ends.wrap size val false = [(2, true), (2, true), (3, false)] := by decide

example : interpret (fun w => w.flatMap (expand size)) val
    (ends.pop [.inr (true, false)]) =
      [(3, true), (8, true), (7, true), (7, false), (2, false), (2, false)] := by
  rw [ends.interpret_pop size rfl]
  decide

example : ends.pop [.inl [(2, true)], .inr (false, false), .inr (true, true)] =
    [.inl [((2, true), none), ((3, true), some (false, false)),
      ((2, false), some (false, true)), ((2, true), some (true, true))],
      .inr (true, true), .inl [((3, false), some (true, false))]] := by decide

example (z : Bool → Word (ℕ × ℕ)) (k : ℕ) (hz : ∀ v, (z v).length ≤ k)
    (hw : ∀ v, weight (runWeight (fun a : ℕ => (a : ZMod 2))) (z v) =
      weight (fun a : ℕ => (a : ZMod 2)) (val v)) :
    ∃ y : Bool → Word ℕ, ∀ v, weight (fun a : ℕ => (a : ZMod 2)) (y v) =
      weight (fun a : ℕ => (a : ZMod 2)) (ends.wrap size val v) := by
  have two (w : ZMod 2) : 2 • w = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨y, _, he, _⟩ := restoreRuns _ two ends size rfl val
    [[.inr (false, true)], [.inr (true, false)]] (n := 4) (by decide) z hz hw
  exact ⟨y, he⟩

end MathlibExt.GroupTheory.WordCompression
