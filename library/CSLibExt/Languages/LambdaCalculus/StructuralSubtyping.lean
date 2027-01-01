/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.FixedPoints

/-!
# Coinductive structural subtyping for type constructors

Each constructor has a structural body in which every child is a named type. A named type
is a first-order term, so Mathlib's term substitution instantiates a constructor in one step.
The two subtyping judgments form a single greatest fixed point. A postfixed pair describes
a possibly infinite derivation by giving a rule at every judgment, with all premises again
in the pair. The judgments occurring in any such derivation give a postfixed pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Languages.LambdaCalculus.StructuralSubtyping

open FirstOrder

/-- A named type with `p` formal parameters and `n` type variables. In
`FirstOrder.Language.Term`, a `func` node applies a constructor to one named type per
argument position (none for a nullary constructor). A `var` leaf denotes a parameter in the
left summand or a type variable in the right summand.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.1 (not read; unverified). -/
abbrev NamedType (L : Language.{0, 0}) (p n : ℕ) := L.Term (Fin p ⊕ Fin n)

/-- A structural type with `p` formal parameters and `n` type variables. All children
are named. Number the finitely many labels consistently across types, allowing empty
label sets. In either quantifier the new variable has index zero.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.1 (not read; unverified). -/
inductive StructuralType (L : Language.{0, 0}) (p n : ℕ)
  /-- Unit. -/
  | unit
  /-- Binary product. -/
  | prod (left right : NamedType L p n)
  /-- Function from `dom` to `cod`. -/
  | arrow (dom cod : NamedType L p n)
  /-- Record with one field per label. -/
  | record (labels : Finset ℕ) (field : labels → NamedType L p n)
  /-- Variant with one alternative per label. -/
  | variant (labels : Finset ℕ) (field : labels → NamedType L p n)
  /-- Universal quantification over a type variable. -/
  | all (body : NamedType L p (n + 1))
  /-- Existential quantification over a type variable. -/
  | ex (body : NamedType L p (n + 1))

/-- A finite signature gives each function symbol of `L` exactly one structural body.
The `p` parameters of a symbol of arity `p` occupy distinct positions in `Fin p`, and the
body has no free type variables. It may refer to any constructor, including itself.
Finiteness restricts the signature as in the definition, though each unfolding uses only
the bodies of the two constructors being compared.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.1 (not read; unverified). -/
structure Signature (L : Language.{0, 0}) where
  /-- The set of constructors across all arities is finite. -/
  finite : Finite (Σ p, L.Functions p)
  /-- The unique definition of each constructor. -/
  body : ∀ {p}, L.Functions p → StructuralType L p 0

variable {L : Language.{0, 0}} {p n : ℕ}

/-- Apply the simultaneous substitution `σ` to a constructor body using
`FirstOrder.Language.Term.subst`. Under either quantifier, `FirstOrder.Language.Term.relabel`
shifts all variables of each actual argument to leave index zero fresh for the binder.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.1 (not read; unverified). -/
def StructuralType.instantiate (σ : Fin p → NamedType L 0 n) :
    StructuralType L p 0 → StructuralType L 0 n :=
  let actual : Fin p ⊕ Fin 0 → NamedType L 0 n := Sum.elim σ Fin.elim0
  let lifted : Fin p ⊕ Fin 1 → NamedType L 0 (n + 1) :=
    Sum.elim (fun i => (σ i).relabel (Sum.map id Fin.succ)) (fun _ => .var (.inr 0))
  fun
  | .unit => .unit
  | .prod a b => .prod (a.subst actual) (b.subst actual)
  | .arrow a b => .arrow (a.subst actual) (b.subst actual)
  | .record s a => .record s fun i => (a i).subst actual
  | .variant s a => .variant s fun i => (a i).subst actual
  | .all a => .all (a.subst lifted)
  | .ex a => .ex (a.subst lifted)

/-- Candidate relations on named and structural types, respectively, with no formal
parameters, indexed by the number of free type variables in scope. -/
abbrev Relations (L : Language.{0, 0}) :=
  (∀ n, NamedType L 0 n → NamedType L 0 n → Prop) ×
  (∀ n, StructuralType L 0 n → StructuralType L 0 n → Prop)

/-- Two applications compare when their independently instantiated bodies compare in
`R.2`. Variables compare only with themselves. No other named types compare.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.2, Fig. 1 (not read; unverified). -/
def namedRule (D : Signature L) (R : Relations L) :
    NamedType L 0 n → NamedType L 0 n → Prop
  | .func t a, .func u b => R.2 n ((D.body t).instantiate a) ((D.body u).instantiate b)
  | .var x, .var y => x = y
  | _, _ => False

/-- One structural rule with named premises in `R.1`. Unit compares with unit. Products,
fields, and bodies of like quantifiers are covariant, as are function results. Function
domains are contravariant. Records require the right labels on the left, variants the
left labels on the right. Different shapes never compare.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.2, Fig. 1 (not read; unverified). -/
def structuralRule (R : Relations L) : StructuralType L 0 n → StructuralType L 0 n → Prop
  | .unit, .unit => True
  | .prod a b, .prod c d => R.1 n a c ∧ R.1 n b d
  | .arrow a b, .arrow c d => R.1 n c a ∧ R.1 n b d
  | .record s a, .record t b => ∃ h : t ⊆ s, ∀ j : t, R.1 n (a ⟨j, h j.property⟩) (b j)
  | .variant s a, .variant t b => ∃ h : s ⊆ t, ∀ i : s, R.1 n (a i) (b ⟨i, h i.property⟩)
  | .all a, .all b | .ex a, .ex b => R.1 (n + 1) a b
  | _, _ => False

/-- The simultaneous monotone operator giving exactly one layer of the named and
structural rules for `D`.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.2, Fig. 1 (not read; unverified). -/
def rules (D : Signature L) : Relations L →o Relations L where
  toFun R := ⟨fun _ => namedRule D R, fun _ => structuralRule R⟩
  monotone' := by
    intro R S h
    constructor
    · intro n a b hab
      change namedRule D R a b at hab
      change namedRule D S a b
      cases a <;> cases b <;> first | exact hab | exact h.2 n _ _ hab
    · intro n a b hab
      change structuralRule R a b at hab
      change structuralRule S a b
      cases a <;> cases b <;> first
        | exact hab
        | exact h.1 _ _ _ hab
        | exact ⟨h.1 n _ _ hab.1, h.1 n _ _ hab.2⟩
        | obtain ⟨inc, fields⟩ := hab
          exact ⟨inc, fun i => h.1 n _ _ (fields i)⟩

/-- Subtyping for `D` is the greatest fixed point of the joint rules, with named
judgments in the first component and structural judgments in the second.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.2, Fig. 1 (not read; unverified). -/
noncomputable def subtyping (D : Signature L) : Relations L := (rules D).gfp

/-- Subtyping is the greatest pair whose judgments all admit a rule with premises in
that pair. This is `OrderHom.isGreatest_gfp_le` for `rules D`.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.2, Fig. 1 (not read; unverified). -/
theorem isGreatest_subtyping (D : Signature L) :
    IsGreatest {R | R ≤ rules D R} (subtyping D) :=
  (rules D).isGreatest_gfp_le

/-- A judgment holds exactly when its rule premises hold in subtyping, by
`OrderHom.map_gfp` for `rules D`.

Source: Henry DeYoung, Andreia Mordido, Frank Pfenning and Ankush Das, “Parametric Subtyping
for Structural Parametric Polymorphism” (2024), <https://doi.org/10.1145/3632932>,
[arXiv v2](https://arxiv.org/pdf/2307.13661v2), §2.2, Fig. 1 (not read; unverified). -/
theorem subtyping_eq (D : Signature L) : subtyping D = rules D (subtyping D) :=
  (rules D).map_gfp.symm

end Cslib.Languages.LambdaCalculus.StructuralSubtyping
