/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBeta

/-!
# The existing untyped beta-conversion term model

The carrier is CSLib's locally closed untyped syntax over symbolic Nat atoms.
No new untyped syntax or reduction relation is introduced. This fixed syntactic
model is not a set-valued interpretation of all Lean universes.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.SystemF

open Cslib.LambdaCalculus.LocallyNameless.Untyped

/-- Locally closed terms in the pinned CSLib untyped calculus. -/
abbrev Model : Type := {t : Term Nat // t.LcAt 0}

/-- Equivalence closure of the existing full-beta reduction. -/
abbrev BetaEq (f g : Model) : Prop :=
  Relation.EqvGen Term.FullBeta f.val g.val

namespace Model

/-- Application in the existing untyped term model preserves local closure. -/
def app (f a : Model) : Model :=
  ⟨.app f.val a.val, by
    simpa only [Term.LcAt, Bool.and_eq_true] using
      And.intro f.property a.property⟩

/-- The Boolean carrier invariant implies CSLib's cofinite local closure. -/
theorem lc (t : Model) : t.val.LC :=
  (Term.lcAt_iff_LC t.val).mp t.property

/-- A symbolic atom is locally closed; it is not a new System F constant. -/
def atom (i : Nat) : Model := ⟨.fvar i, rfl⟩

end Model

namespace BetaEq

/-- Upstream beta equivalence is reflexive. -/
@[refl] theorem refl (f : Model) : BetaEq f f := Relation.EqvGen.refl f.val

/-- Upstream beta equivalence is symmetric. -/
@[symm] theorem symm {f g : Model} (h : BetaEq f g) : BetaEq g f :=
  Relation.EqvGen.symm f.val g.val h

/-- Upstream beta equivalence is transitive. -/
@[trans] theorem trans {f g h : Model} (hfg : BetaEq f g)
    (hgh : BetaEq g h) : BetaEq f h :=
  Relation.EqvGen.trans f.val g.val h.val hfg hgh

/-- A map `F` sending every `r`-step to an `s`-step sends `EqvGen r`-related
elements to `EqvGen s`-related elements. -/
private theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (F : α → β) (hF : ∀ x y, r x y → s (F x) (F y)) {x y : α}
    (h : Relation.EqvGen r x y) : Relation.EqvGen s (F x) (F y) := by
  have : IsEquiv α (fun a b => Relation.EqvGen s (F a) (F b)) :=
    ((Relation.EqvGen.is_equivalence s).comap F).isEquiv
  exact Relation.EqvGen.eqvGen_le
    (r' := fun a b => Relation.EqvGen s (F a) (F b))
    (fun a b hab => Relation.EqvGen.rel (F a) (F b) (hF a b hab)) x y h

/-- Application preserves beta equivalence in its function position. -/
theorem appFun {f g : Model} (h : BetaEq f g) (a : Model) :
    BetaEq (Model.app f a) (Model.app g a) :=
  eqvGen_map (fun t => Term.app t a.val) (fun _ _ hs => Term.Xi.appR a.lc hs) h

/-- Application preserves beta equivalence in its argument position. -/
theorem appArg (f : Model) {a b : Model} (h : BetaEq a b) :
    BetaEq (Model.app f a) (Model.app f b) :=
  eqvGen_map (fun t => Term.app f.val t) (fun _ _ hs => Term.Xi.appL f.lc hs) h

end BetaEq

end Cslib.Languages.LambdaCalculus.SystemF
