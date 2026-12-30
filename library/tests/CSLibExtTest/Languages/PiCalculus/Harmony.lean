/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Languages.PiCalculus.Harmony

/-! # Tests of π-calculus harmony on open processes -/

open Cslib.PiCalculus Cslib.PiCalculus.Harmony

example (a b : Name) (p q : Proc) :
    Lab (.par (.out a b p) (.inp a q)) .tau (.par p (subst q b)) :=
  .commL (.send a b p) (.recv a q)

example (a : Name) (p q : Proc) (hp : Core p) (hq : Core q) :
    Step (.par (.nu (.out (liftName 0 a) (.var 0) p)) (.inp a q)) (.nu (.par p q)) :=
  (harmony.2 (.par (.nu (.out (liftName 0 a) (.var 0) p)) (.inp a q)) _ ⟨hp, hq⟩).mpr
    ⟨_, .closeL (.extrude (.send _ _ _)) (.recv _ _), .refl _⟩

-- Moving the input through a restriction must exchange the two binders.
example (a : Name) (p : Proc) (hp : Core p) :
    ∃ r, Lab (.par (.nu (.inp (liftName 0 a) p)) .nil) (.recv a) r ∧
      Cong r (.nu (swapProc 0 p)) :=
  harmony.1 (.par (.nu (.inp (liftName 0 a) p)) .nil) _ ⟨hp, trivial⟩ (.par_nil _)
    (.recv a) _ (.hide (.recv _ _))

example (p : Proc) :
    Lab (.nu (.nu (.out (.var 2) (.var 1) p))) (.sendBound (.var 0)) (.nu p) :=
  .extrude (.hide (.send _ _ _))

example (p : Proc) (a : Name) (r : Proc) : ¬Lab (.nu (.inp (.var 0) p)) (.recv a) r := by
  intro h
  cases h with
  | hide t =>
    cases a <;> simp [up, mapAct, liftName] at t <;> cases t
