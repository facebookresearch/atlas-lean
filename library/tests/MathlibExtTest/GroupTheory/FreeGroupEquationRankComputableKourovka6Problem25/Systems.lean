/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Systems
import Mathlib.Data.ZMod.Basic

namespace MathlibExt.GroupTheory.WordCompression

private def system : Equations ℕ Unit :=
  [([.inr ((), true)], [.inl [(1, true), (1, true)]]),
   ([.inr ((), false)], [.inl [(1, false), (1, false)]])]

private def z (_ : Unit) : Word ℕ := [(1, true), (1, true)]

example : system.Fits 4 := by constructor <;> decide

example (h : system.Strict z 2) :
    ∃ (r : Equations (Word (ℕ × ℕ)) Unit) (b : Unit → Word (Word (ℕ × ℕ))),
      r.Strict b 1 ∧ r.Fits 4 := by
  have two (a : ZMod 2) : 2 • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨r, b, hr, fit, _⟩ := Equations.round (fun i : ℕ => (i : ZMod 2)) two
    (show system.Fits 4 by constructor <;> decide) h
  exact ⟨r, b, hr, fit⟩

example : system.Strict z 2 := by
  constructor
  · simp [Equations.Solves, system, interpret, z, FreeGroup.invRev]
  · intro i
    exact le_rfl
  · simp [z, FreeGroup.IsReduced, List.isChain_cons_cons]
  · simp [system, Equations.sides, interpret, z, FreeGroup.invRev, FreeGroup.IsReduced,
      List.isChain_cons_cons]

end MathlibExt.GroupTheory.WordCompression
