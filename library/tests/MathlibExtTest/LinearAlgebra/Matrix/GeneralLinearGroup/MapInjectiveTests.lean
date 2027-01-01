/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.MapInjective
import Mathlib.Data.ZMod.Basic

/-! # Tests for detecting injective coefficients in finite GL -/

open Matrix Matrix.GeneralLinearGroup

namespace MapInjectiveTest

example {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) : Function.Injective (mapRingHom (n := Fin 0) f) :=
  mapRingHom_injective f hf

example {n R S : Type*} [Fintype n] [DecidableEq n] [Ring R] [Semiring S]
    (f : R →+* S) {i j : n} (hij : i ≠ j)
    (hGL : Function.Injective (mapRingHom (n := n) f)) : Function.Injective f :=
  (mapRingHom_injective_iff_of_ne f hij).1 hGL

private def intTransvection (a : ℤ) : GL (Fin 2) ℤ :=
  elementary 0 1 (by decide) a

private theorem intTransvection_entry (a : ℤ) : (intTransvection a).val 0 1 = a := by
  simp [intTransvection, coe_elementary, Matrix.single]

example :
    intTransvection 0 ≠ intTransvection 2 ∧
      mapRingHom (Int.castRingHom (ZMod 2)) (intTransvection 0) =
        mapRingHom (Int.castRingHom (ZMod 2)) (intTransvection 2) ∧
      ¬ Function.Injective (mapRingHom (n := Fin 2) (Int.castRingHom (ZMod 2))) := by
  have hne : intTransvection 0 ≠ intTransvection 2 := by
    intro h
    have hentry := congrArg (fun g : GL (Fin 2) ℤ => g.val 0 1) h
    have h02 : (0 : ℤ) = 2 := by simpa only [intTransvection_entry] using hentry
    exact (by decide : (0 : ℤ) ≠ 2) h02
  have hcast : Int.castRingHom (ZMod 2) 0 = Int.castRingHom (ZMod 2) 2 := by
    change (0 : ZMod 2) = 2
    decide
  have hmap :
      mapRingHom (Int.castRingHom (ZMod 2)) (intTransvection 0) =
        mapRingHom (Int.castRingHom (ZMod 2)) (intTransvection 2) := by
    simp only [intTransvection, mapRingHom_elementary, hcast]
  refine ⟨hne, hmap, ?_⟩
  intro hGL
  have hf := (mapRingHom_injective_iff_of_ne (Int.castRingHom (ZMod 2))
    (show (0 : Fin 2) ≠ 1 by decide)).1 hGL
  exact (by decide : (0 : ℤ) ≠ 2) (hf hcast)

end MapInjectiveTest
