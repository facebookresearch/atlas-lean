/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Modal.Kozen

/-!
# Tests for Kozen's Hilbert calculus

Unfold a greatest fixpoint, use necessitation to discharge a coinduction premise, and check
that substitution under another binder neither captures a free letter nor opens the wrong hole.
-/

namespace KozenTests

open Cslib.Modal.Kozen Cslib.Modal.Kozen.Formula

-- Two distinct actions can occur in the same K instance.
example : KozenProvable (imp (.modal false true (imp (.modal true false (.const true))
    (.lit (false, ())))) (imp (.modal false true (.modal true false (.const true)))
    (.modal false true (.lit (false, ()))))) := .K _ _ _

-- The unfolding really substitutes the fixed point, not its least-fixpoint dual.
example : KozenProvable (A := Bool) (P := Unit) (imp
    (.fix true (.binary false (.lit (some (false, ()))) (.modal false true (.lit none))))
    (.binary false (.lit (false, ())) (.modal false true
      (.fix true (.binary false (.lit (some (false, ()))) (.modal false true (.lit none))))))) :=
  kozen_nu_axiom _

/-- **Coinduction from truth.** In the one-action calculus $\top\to\nu X.\Box X$ follows by
coinduction, since necessitation gives $\Box\top$ and hence $\top\to\Box\top$. -/
public theorem top_coinduction : KozenProvable (A := Unit) (P := Unit)
    (imp (.const true) (.fix true (.modal false () (.lit none)))) := by
  apply kozen_nu_rule
  have hTop : KozenProvable (A := Unit) (P := Unit) (.const true) :=
    .tautology (n := 0) (.const true) (fun _ => rfl) Fin.elim0
  have hBox := KozenProvable.necessitate () hTop
  apply KozenProvable.mp hBox
  exact .tautology (n := 1) (.or (.not (.input 0)) (.or (.const false) (.input 0)))
    (fun v => by cases hb : v 0 <;> simp [Cslib.Complexity.BooleanFormula.eval, hb])
    (fun _ => .modal false () (.const true))

-- The old hole crosses the inner binder; that binder's own literal is untouched.
example : Form.plug (A := Bool) (.fix false (.binary false (.lit (some none)) (.lit none)))
    (.modal true false (.lit (true, ()))) =
    .fix false (.binary false (.modal true false (.lit (some (true, ())))) (.lit none)) := rfl

-- Negative free variables are genuine complements, including under a labelled modality.
example : neg (A := Bool) (.modal false false (.lit (false, ()))) =
    .modal true false (.lit (true, ())) := rfl

-- Substitution through a negative occurrence complements the whole replacement.
example : substVar (A := Bool) (.lit (true, none)) (.modal false true (.lit (false, ()))) =
    .modal true true (.lit (true, ())) := rfl

example : PositiveIn (A := Unit) (P := Unit) (.modal false () (.lit (false, none))) :=
  ⟨.modal false () (.lit none), rfl⟩

example : ¬ PositiveIn (A := Unit) (P := Unit) (.lit (true, none)) := by
  rintro ⟨g, hg⟩
  cases g with
  | lit l => cases l <;> simp [openVariable, Form.transform, Option.elim] at hg
  | const | binary | modal | fix => contradiction

-- The bridge separates the bound index, the first free index and a negative atom.
example : ofMuFormula (.mu (.and (.var 0) (.or (.var 1) (.natom ())))) =
    .fix false (.binary false (.lit none) (.binary true (.lit (some (false, Sum.inr 0)))
      (.lit (some (true, Sum.inl ()))))) := rfl

end KozenTests
