/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.SystemF.CurryHoward

/-! # Tests for the System F correspondence -/

open Cslib.Languages.LambdaCalculus.SystemF Cslib.Logic.QuantifiedPL

private abbrev ident : Ty 0 := .all (.arr (.var 0) (.var 0))

-- A closed polymorphic identity gives a theorem with no assumptions in the full logic.
example : Derives ∅ (.all (.imp (.var 0) (.var 0)) : Formula 0) := by
  have h := (curry_howard (m := 0) Fin.elim0 ident).mp
    ⟨_, .tabs (.lam (.var 0))⟩
  simpa only [Finset.univ_eq_empty, Finset.image_empty, ident, Ty.toFormula_def] using h.toDerives

-- Instantiate the quantified identity at its own type and apply it to itself.
example : ∃ t, Typing (n := 0) (m := 0) Fin.elim0 t ident := by
  apply (curry_howard _ _).mpr
  rw [Finset.univ_eq_empty, Finset.image_empty]
  have h : DerivesAllImp ∅ ident := by
    apply DerivesAllImp.allI
    rw [Finset.image_empty]
    exact .impI (.ax (Finset.mem_insert_self _ _))
  exact .impE (.allE ident h) h

-- Two variables give one hypothesis, which stays free under the new quantifier.
example (A : Ty 1) : ∃ t, Typing (fun _ : Fin 2 => A) t (.all (A.rename Fin.succ)) := by
  apply (curry_howard _ _).mpr
  rw [Finset.image_const Finset.univ_nonempty]
  exact .allI (.ax (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)))
