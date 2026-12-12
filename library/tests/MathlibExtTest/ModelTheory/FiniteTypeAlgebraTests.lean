/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Tests for algebras of a finite type in MathlibExt.
-/
module

public import MathlibExt.ModelTheory.FiniteTypeAlgebra
public import MathlibExt.ModelTheory.GroupLanguage
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Order

@[expose] public section

namespace MathlibExtTest.ModelTheory.FiniteTypeAlgebraTests

open FirstOrder Language Structure

universe u v w

attribute [local instance] groupLanguageStructure Language.emptyStructure

/-- **A group is an algebra of a finite type.** The signature of groups has one symbol of each
arity $0$, $1$ and $2$ and no relation symbols, so it is a finite type, and every group, with its
identity, inversion and multiplication, is an algebra of that type. -/
example (G : Type u) [Group G] : IsFiniteTypeAlgebra groupLanguage G := by
  refine ⟨fun n => (inferInstance : IsEmpty Empty), ?_, ⟨1⟩⟩
  refine Finite.of_surjective
    (![⟨0, GroupFunction.one⟩, ⟨1, GroupFunction.inv⟩, ⟨2, GroupFunction.mul⟩] :
      Fin 3 → Σ n, groupLanguage.Functions n) ?_
  rintro ⟨_, f⟩
  cases f
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- **The nullary group symbol names the identity.** In a group, the constant symbol of the
signature of groups names the element $1$. -/
example (G : Type u) [Group G] :
    constantMap (L := groupLanguage) (M := G) GroupFunction.one = 1 :=
  rfl

/-- **Nullary operations are elements.** In any structure, the operation of a symbol of arity $0$
takes the same value, the element the symbol names, at the only tuple of length $0$. -/
example (L : Language.{u, v}) (A : Type w) [L.Structure A] (c : L.Functions 0) (x : Fin 0 → A) :
    funMap c x = (c : A) :=
  funMap_eq_coe_constants

/-- **The empty type is no algebra.** The universe of an algebra is nonempty: the structure for the
language with no symbols on the empty type is not an algebra of a finite type. -/
example : ¬ IsFiniteTypeAlgebra Language.empty Empty :=
  fun h => h.nonempty.elim isEmptyElim

/-- **No symbols on one point.** The language with no symbols is a finite type, and a one-point
type is an algebra of it. -/
example : IsFiniteTypeAlgebra Language.empty Unit :=
  ⟨fun _ => (inferInstance : IsEmpty Empty),
    Finite.of_injective (β := Empty) (fun s => s.2) fun s => s.2.elim, ⟨()⟩⟩

/-- **Infinitely many symbols are no finite type.** The language with one constant symbol for each
natural number has no algebra of a finite type. -/
example (A : Type w) [(constantsOn ℕ).Structure A] : ¬ IsFiniteTypeAlgebra (constantsOn ℕ) A := by
  intro h
  have := h.finite_functions
  have : Finite ℕ := Finite.of_injective
    (fun k : ℕ => (⟨0, k⟩ : Σ n, (constantsOn ℕ).Functions n)) fun _ _ hk => sigma_mk_injective hk
  exact not_finite ℕ

/-- **Relation symbols are excluded.** A structure for the language of orders, whose symbol is a
binary relation, is not an algebra of a finite type. -/
example (A : Type w) [Language.order.Structure A] : ¬ IsFiniteTypeAlgebra Language.order A :=
  fun h => (h.isAlgebraic 2).false leSymb

/-- **An algebra of a finite type is given by its operations.** For a language with no relation
symbols, two structures on the same type with the same operations are equal. -/
example (L : Language.{u, v}) [L.IsAlgebraic] (A : Type w) (S T : L.Structure A)
    (h : ∀ n (f : L.Functions n) (x : Fin n → A), S.funMap f x = T.funMap f x) : S = T := by
  obtain ⟨fS, rS⟩ := S
  obtain ⟨fT, rT⟩ := T
  congr
  · funext n f x
    exact h n f x
  · funext n r
    exact isEmptyElim r

/-- **Finitely many finite algebras of a finite type on a finite set.** For a language with
finitely many function symbols and no relation symbols, a structure on a finite type is given by
the tables of its operations, so there are finitely many of them. -/
example (L : Language.{u, v}) [L.IsAlgebraic] [Finite (Σ n, L.Functions n)] (A : Type w)
    [Finite A] : Finite (L.Structure A) := by
  refine Finite.of_injective
    (fun S : L.Structure A => fun s : Σ n, L.Functions n => S.funMap s.2) ?_
  rintro ⟨fS, rS⟩ ⟨fT, rT⟩ h
  congr
  · funext n f x
    exact congrFun (congrFun h ⟨n, f⟩) x
  · funext n r
    exact isEmptyElim r

end MathlibExtTest.ModelTheory.FiniteTypeAlgebraTests
