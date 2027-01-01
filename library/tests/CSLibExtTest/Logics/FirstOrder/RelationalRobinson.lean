/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.RelationalRobinson

namespace RelationalRobinsonTest

open Cslib.Logic.FOL.QL0 Cslib.Logic.FOL.QL0.Formula

private def atom : Formula := add (.var 0) (.var 1) (.var 2)

-- Replacement changes one designated argument, even with other free parameters.
example : atom.replace 1 (.succ (.var 3)) = add (.var 0) (.succ (.var 3)) (.var 2) := rfl

example : (all 1 atom).replace 1 (.var 0) = all 1 atom := rfl

example : ¬ (all 0 atom).FreeFor 1 (.succ (.var 0)) := by
  simp [FreeFor, freeVars, atom, Term.toArithmetic, FirstOrder.Language.Term.varFinset]

example : (ex 0 atom).FreeFor 3 (.var 0) := by
  simp [FreeFor, freeVars, atom, Term.toArithmetic]

example : (ex 1 atom).freeVars = {0, 2} := by
  ext i
  simp [freeVars, atom, Term.toArithmetic]
  omega

-- Open assumptions and explicit equality transport.
example : Derives {atom} (disj atom bot) :=
  .mp (.hyp (Set.mem_singleton _)) (.disjLeft atom bot)

example : Derives ∅ (imp (eq (.var 1) (.var 3)) (imp atom (add (.var 0) (.var 3) (.var 2)))) :=
  .formulaCongr 1 3 atom trivial

example : Derives ∅ (imp (eq (.var 0) (.var 1)) (eq (.succ (.var 0)) (.succ (.var 1)))) :=
  .termCongr 0 1 (.succ (.var 0))

example : Derives ∅ (imp (all 0 atom) (add .zero (.var 1) (.var 2))) :=
  .allElim (t := .zero) trivial

example : Derives ∅ (imp atom (all 3 atom)) := by
  apply Derives.allIntro _ (.ident atom)
  simp [atom, freeVars, Term.toArithmetic]

example : Derives ∅ (imp (ex 3 atom) atom) := by
  apply Derives.exElim _ (.ident atom)
  simp [atom, freeVars, Term.toArithmetic]

example : numeralDisj 0 0 0 = eq (.var 0) .zero := rfl

example : numeralDisj 0 0 2 = disj (eq (.var 0) .zero)
    (disj (eq (.var 0) (numeral 1)) (eq (.var 0) (numeral 2))) := rfl

example : IsSigmaOne (ex 0 (boundedAll 1 2 (by decide) (boundedEx 2 3 (by decide) atom))) :=
  ⟨0, _, .all (by decide) (.ex (by decide) (.add _ _ _)), rfl⟩

example : Derives Robinson (neq (numeral 1) (numeral 2)) :=
  .hyp (IsRobinsonAxiom.distinct (by decide))

example : Realize (fun _ ↦ 7) (iff (add (numeral 4) (numeral 3) (.var 0))
    (eq (numeral 7) (.var 0))) :=
  realize_robinson _ (IsRobinsonAxiom.add 4 3 0)

example : Realize (fun _ ↦ 12) (mul (numeral 3) (numeral 4) (.var 0)) := rfl

example : ¬ Realize (fun _ ↦ 3) (numeralDisj 0 0 2) := by
  rw [realize_numeralDisj_iff, Cslib.Logic.FOL.Arithmetic.realize_eqNumeralDisj,
    Cslib.Logic.FOL.Arithmetic.realize_bvar]
  exact (by decide : ¬ 3 ≤ 2)

end RelationalRobinsonTest
