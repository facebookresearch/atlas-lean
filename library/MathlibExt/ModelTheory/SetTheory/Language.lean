/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.SetTheory.Zermelo
public import Mathlib.Tactic.FinCases

/-!
# The relational language of material set theory

The language has equality and one binary membership relation, with no
function or constant symbols. Its structures are arbitrary types with a
binary relation; neither transitivity nor external well-foundedness is built
into the language. Formulas and their semantics use Mathlib's first-order
syntax, including bounded variable scopes and finite parameter tuples.

## References

* [M. Shulman, *Comparing material and structural set theories*
  (§2, material set theory)][shulman2018materialStructural]
-/

@[expose] public section

namespace FirstOrder.SetTheory

/-- The pure membership language already used by the Zermelo formalization. -/
abbrev language := FirstOrder.Language.setMembershipLanguage

/-- The membership language has no function symbols. -/
instance instLanguageIsRelational : language.IsRelational := fun _ => by
  change IsEmpty Empty
  infer_instance

/-- The unique binary membership symbol of the existing language. -/
def membershipSymbol : language.Relations 2 :=
  FirstOrder.Language.SetMembership.membershipSymbol

universe u w

/-- Interpret the language by any binary relation, including a nonstandard model's membership. -/
@[instance_reducible]
def structureOfRelation {M : Type u} (r : M → M → Prop) : language.Structure M :=
  FirstOrder.Language.SetMembership.membershipStructure r

/-- Read the membership relation of an arbitrary first-order structure. -/
def Membership {M : Type u} [language.Structure M] (x y : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := language) membershipSymbol ![x, y]

/-- An explicitly supplied relation is exactly the interpreted membership relation. -/
theorem membership_structureOfRelation {M : Type u} (r : M → M → Prop) (x y : M) :
    letI := structureOfRelation r
    Membership x y ↔ r x y := Iff.rfl

/-- Pure membership terms are variables; there are no hidden set constructors. -/
theorem term_eq_var {α : Type w} (t : language.Term α) : ∃ x, t = .var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | func f _ => exact Empty.elim f

/-- A formula with no free variables and n currently bound variables. -/
abbrev BoundedFormula (n : ℕ) := language.BoundedFormula Empty n

/-- A term with no free variables and n currently bound variables. -/
abbrev BoundedTerm (n : ℕ) := language.Term (Empty ⊕ Fin n)

/-- A bound variable is indexed by its de Bruijn level. -/
def bvar {n : ℕ} (i : Fin n) : BoundedTerm n := .var (.inr i)

/-- Add a bound variable at the end of the scope, retaining every existing variable level. -/
def weakenTerm {n : ℕ} (t : BoundedTerm n) : BoundedTerm (n + 1) :=
  t.relabel (Sum.map id Fin.castSucc)

/-- Apply membership to two terms in a fixed variable scope. -/
def mem {n : ℕ} (x y : BoundedTerm n) : BoundedFormula n := .rel membershipSymbol ![x, y]

/-- Bound-variable membership realizes as the structure's binary relation in the specified order. -/
theorem realize_mem {M : Type u} [language.Structure M] {n : ℕ}
    (x y : BoundedTerm n) (w : Empty → M) (v : Fin n → M) :
    (mem x y).Realize w v ↔
      Membership (x.realize (Sum.elim w v)) (y.realize (Sum.elim w v)) := by
  have h : (fun i : Fin 2 => (![x, y] i).realize (Sum.elim w v)) =
      ![x.realize (Sum.elim w v), y.realize (Sum.elim w v)] := by
    funext i
    fin_cases i <;> rfl
  change FirstOrder.Language.Structure.RelMap (L := language) membershipSymbol _ ↔ _
  rw [h]
  rfl

/-- Weakening a term retains its value when a new bound variable is appended. -/
theorem realize_weakenTerm {M : Type u} [language.Structure M] {n : ℕ}
    (t : BoundedTerm n) (w : Empty → M) (v : Fin n → M) (a : M) :
    (weakenTerm t).realize (Sum.elim w (Fin.snoc v a)) =
      t.realize (Sum.elim w v) := by
  rw [weakenTerm, FirstOrder.Language.Term.realize_relabel]
  congr 1
  funext i
  cases i with
  | inl i => cases i
  | inr i => simp

end FirstOrder.SetTheory
