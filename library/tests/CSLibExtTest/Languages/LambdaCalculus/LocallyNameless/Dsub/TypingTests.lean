/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.LocallyNameless.Dsub.Typing

/-! # D-sub: opening, dependent typing and bounds -/

namespace Cslib.LambdaCalculus.LocallyNameless.Dsub

example : Value (.tag (.path (.fvar 7)) : Term 0) := .tag _

example : Value (.abs .top (.var (.bvar 0)) : Term 0) := .abs _ _

example : ¬ Value (.app (.fvar 1) (.fvar 2) : Term 0) := by
  intro h
  cases h

-- Subsumption cannot introduce a variable absent from the empty context.
example (x : ℕ) (T : Ty 0) : ¬ Typing [] (.var (.fvar x)) T := by
  intro h
  generalize hΓ : ([] : Env) = Γ at h
  generalize ht : (Term.var (.fvar x) : Term 0) = t at h
  induction h using Typing.rec (motive_2 := fun _ _ _ _ => True) with
  | var hmem => simp [← hΓ] at hmem
  | sub _ _ ih _ => exact ih hΓ ht
  | _ => trivial

-- Opening reaches a parameter type, an argument and a path under two more binders.
-- The function variable bound by the lambda and the path bound by the let stay put.
example :
    (Term.abs (.path (.bvar 0))
      (.let' (.app (.bvar 0) (.bvar 1))
        (.tag (.bnd (.path (.bvar 2)) (.path (.bvar 0)))) : Term 2)).open' 4 =
    .abs (.path (.fvar 4))
      (.let' (.app (.bvar 0) (.fvar 4))
        (.tag (.bnd (.path (.fvar 4)) (.path (.bvar 0))))) := by
  rfl

-- A binder's own paths do not contribute to the free names of its function type.
example :
    (Ty.all (.path (.fvar 3)) (.bnd (.path (.bvar 0)) (.path (.fvar 7))) : Ty 0).fv =
      {3, 7} := by
  simp [Ty.fv]

-- The type tag in the body and both bounds in the result mention the parameter.
example : Typing [] (.abs (.bnd .bot .top) (.tag (.path (.bvar 0))))
    (.all (.bnd .bot .top) (.bnd (.path (.bvar 0)) (.path (.bvar 0)))) :=
  .allI ∅ fun _ _ => .typI

-- Application substitutes the argument, not the function, for the outer binder.
example : Typing [⟨5, .all .top (.all .top (.bnd (.path (.bvar 1)) (.path (.bvar 0))))⟩,
    ⟨8, .top⟩] (.app (.fvar 5) (.fvar 8)) (.all .top (.bnd (.path (.fvar 8)) (.path (.bvar 0)))) :=
  .allE (S := .top) (U := .all .top (.bnd (.path (.bvar 1)) (.path (.bvar 0))))
    (.var rfl) (.var rfl)

-- The let result mentions 3. Freshness for that result preserves the lookup of 3.
example : Typing [⟨3, .bnd .top .top⟩] (.let' (.tag .bot) (.var (.bvar 0)))
    (.path (.fvar 3)) := by
  refine .let' ∅ (.sub .typI .top) ?_
  intro x hx
  have h : 3 ≠ x := by simpa [Ty.fv, ne_comm] using hx
  exact .sub (S := .top) (.var (by simp)) (.sel1 (U := .top) (.var (by simp [h])))

-- In a function comparison, only the right domain supplies this upper bound.
example : Sub [] (.all .top (.path (.bvar 0))) (.all (.bnd .top .bot) .bot) := by
  refine .all ∅ .top ?_
  intro x _
  exact .sel2 (S := .top) (U := .bot) (.var (by simp))

-- Selection can use a type obtained by subsumption rather than by lookup alone.
example : Sub [⟨0, .bnd .top .bot⟩] (.path (.fvar 0)) .top :=
  .sel2 (S := .bot) (.sub (.var (T := .bnd .top .bot) rfl) (.bnd .bot .top))

-- Bad bounds entail the comparison even for two arbitrary types.
example (S U : Ty 0) : Sub [⟨0, .bnd S U⟩] S U := by
  have h : Typing [⟨0, .bnd S U⟩] (.var (.fvar 0)) (.bnd S U) := .var rfl
  exact .trans (.sel1 h) (.sel2 h)

example (T : Ty 0) : Sub [] (.bnd T T) (.bnd .bot T) := .bnd .bot .refl

end Cslib.LambdaCalculus.LocallyNameless.Dsub
