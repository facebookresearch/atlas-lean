/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.NMatrix
public import Mathlib.ModelTheory.Semantics
import Mathlib.Tactic.Tauto

/-!
# Denotations in the Sentential Calculus with Identity

SCI uses a deterministic logical matrix. Formulas denote elements of its carrier.
Designation tests truth, while the identity connective compares the denotations.
-/

@[expose] public section

universe u

namespace Cslib.Logic.SCI

/-- The three primitive symbols of SCI, indexed by arity. -/
inductive Connective : ℕ → Type
  /-- Negation. -/
  | neg : Connective 1
  /-- Material implication. -/
  | imp : Connective 2
  /-- Propositional identity. -/
  | ident : Connective 2

/-- SCI formulas are terms in these three symbols with atoms indexed by ℕ.

Source: Golińska-Pilarek, Huuskonen and Zawidzki, [*Tableau-based Decision Procedure for
Non-Fregean Logic of Sentential Identity*](https://doi.org/10.1007/978-3-030-79876-5_3),
CADE-28 (2021); [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §2, syntax,
clauses (1)–(3), and the distinction between abbreviations and independent connectives
after Example 1 (not read; unverified). -/
abbrev Formula := NMatrix.Formula Connective ℕ

/-- Negation of a formula. -/
def neg (A : Formula) : Formula := FirstOrder.Language.Functions.apply₁ Connective.neg A

/-- Material implication. -/
def imp (A B : Formula) : Formula := FirstOrder.Language.Functions.apply₂ Connective.imp A B

/-- Identity is a binary connective of the object language. -/
def ident (A B : Formula) : Formula := FirstOrder.Language.Functions.apply₂ Connective.ident A B

/-- Conjunction abbreviates ¬(A → ¬B). -/
def conj (A B : Formula) : Formula := neg (imp A (neg B))

/-- The material biconditional abbreviates (A → B) ∧ (B → A) with this fixed conjunction. -/
def biconditional (A B : Formula) : Formula := conj (imp A B) (imp B A)

/-- An SCI model assigns total operations to the three symbols. Their designation
conditions constrain the truth status of each output, allowing several denotations
with the same status.

Source: Golińska-Pilarek, Huuskonen and Zawidzki, [*Tableau-based Decision Procedure for
Non-Fregean Logic of Sentential Identity*](https://doi.org/10.1007/978-3-030-79876-5_3),
CADE-28 (2021); [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §2, syntax,
clauses (1)–(3), and the distinction between abbreviations and independent connectives
after Example 1 (not read; unverified).

Source: Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic
SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2 (2019), formulas, models, satisfaction
and validity (not read; unverified). -/
structure Model (U : Type u) where
  /-- The carrier of propositions is inhabited. -/
  nonempty : Nonempty U
  /-- The propositions that count as true. -/
  designated : Set U
  /-- Negation on propositions. -/
  neg : U → U
  /-- Implication on propositions. -/
  imp : U → U → U
  /-- Identity returns a proposition in the same carrier. -/
  ident : U → U → U
  /-- Negation reverses designation. -/
  neg_mem (x : U) : neg x ∈ designated ↔ x ∉ designated
  /-- Implication is designated when the antecedent is undesignated or the consequent
  is designated, and only then. -/
  imp_mem (x y : U) : imp x y ∈ designated ↔ x ∉ designated ∨ y ∈ designated
  /-- Identity is designated precisely for equal inputs. -/
  ident_mem (x y : U) : ident x y ∈ designated ↔ x = y

namespace Model

variable {U : Type u} (M : Model U)

/-- The interpretation of the three function symbols by the model operations. -/
@[instance_reducible]
def toStructure : (NMatrix.language Connective).Structure U where
  funMap s xs := match s with
    | .neg => M.neg (xs 0)
    | .imp => M.imp (xs 0) (xs 1)
    | .ident => M.ident (xs 0) (xs 1)

/-- The logical matrix with the same designated set and one output per input tuple. -/
def toNMatrix : NMatrix Connective U where
  values_nonempty := M.nonempty
  designated := M.designated
  outputs s xs := {M.toStructure.funMap s xs}
  outputs_nonempty _ _ := Set.singleton_nonempty _

/-- Every SCI model gives a deterministic logical matrix. -/
theorem deterministic : M.toNMatrix.Deterministic :=
  fun _ _ ↦ ⟨_, rfl⟩

/-- Extend the assignment on atoms to denotations by recursive term evaluation. -/
def denote (v : ℕ → U) : Formula → U :=
  letI _interpretation := M.toStructure
  FirstOrder.Language.Term.realize v

/-- Denotations under an assignment form a matrix valuation by
`FirstOrder.Language.Term.realize_func` and the singleton output rule. -/
theorem isValuation_denote (v : ℕ → U) : M.toNMatrix.IsValuation (M.denote v) :=
  fun _ _ ↦ rfl

/-- The matrix valuations are exactly the extensions of assignments on the atoms.
Uniqueness for fixed atom values is `NMatrix.Deterministic.valuation_eq`. -/
theorem isValuation_iff (w : Formula → U) :
    M.toNMatrix.IsValuation w ↔ ∃ v : ℕ → U, M.denote v = w := by
  constructor
  · intro hw
    exact ⟨fun i ↦ w (.var i), NMatrix.Deterministic.valuation_eq M.deterministic
      (M.isValuation_denote _) hw (fun _ ↦ rfl)⟩
  · rintro ⟨v, rfl⟩
    exact M.isValuation_denote v

/-- Satisfaction means designation of the denotation under the given assignment.

Source: Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic
SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2 (2019), formulas, models, satisfaction
and validity (not read; unverified). -/
def Satisfies (v : ℕ → U) (A : Formula) : Prop := M.denote v A ∈ M.designated

/-- Every model has a designated proposition and an undesignated proposition. -/
theorem both_statuses : M.designated.Nonempty ∧ M.designatedᶜ.Nonempty := by
  obtain ⟨x⟩ := M.nonempty
  by_cases hx : x ∈ M.designated
  · exact ⟨⟨x, hx⟩, M.neg x, fun h ↦ (M.neg_mem x).mp h hx⟩
  · exact ⟨⟨M.neg x, (M.neg_mem x).mpr hx⟩, x, hx⟩

/-- The satisfaction clause for negation is `Model.neg_mem` on the denotation. -/
theorem satisfies_neg (v : ℕ → U) (A : Formula) :
    M.Satisfies v (SCI.neg A) ↔ ¬ M.Satisfies v A :=
  M.neg_mem _

/-- The satisfaction clause for implication is `Model.imp_mem` on denotations. -/
theorem satisfies_imp (v : ℕ → U) (A B : Formula) :
    M.Satisfies v (SCI.imp A B) ↔ ¬ M.Satisfies v A ∨ M.Satisfies v B :=
  M.imp_mem _ _

/-- By `Model.ident_mem`, satisfaction of identity compares the actual denotations. -/
theorem satisfies_ident (v : ℕ → U) (A B : Formula) :
    M.Satisfies v (SCI.ident A B) ↔ M.denote v A = M.denote v B :=
  M.ident_mem _ _

/-- The chosen expansion of conjunction is designated exactly when both inputs are. -/
theorem satisfies_conj (v : ℕ → U) (A B : Formula) :
    M.Satisfies v (conj A B) ↔ M.Satisfies v A ∧ M.Satisfies v B := by
  simp only [conj, satisfies_neg, satisfies_imp]
  tauto

/-- The biconditional compares the truth statuses of the inputs. -/
theorem satisfies_biconditional (v : ℕ → U) (A B : Formula) :
    M.Satisfies v (biconditional A B) ↔ (M.Satisfies v A ↔ M.Satisfies v B) := by
  simp only [biconditional, satisfies_conj, satisfies_imp]
  tauto

end Model

/-- Validity quantifies over every model in the given universe and every assignment.

Source: Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic
SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2 (2019), formulas, models, satisfaction
and validity (not read; unverified). -/
def Valid (A : Formula) : Prop :=
  ∀ (U : Type u) (M : Model U) (v : ℕ → U), M.Satisfies v A

/-- A single model and assignment witnessing satisfaction suffice for satisfiability.

Source: Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic
SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2 (2019), formulas, models, satisfaction
and validity (not read; unverified). -/
def Satisfiable (A : Formula) : Prop :=
  ∃ (U : Type u) (M : Model U) (v : ℕ → U), M.Satisfies v A

/-- Validity is consequence from no premises in each associated logical matrix. -/
theorem valid_iff (A : Formula) :
    Valid.{u} A ↔ ∀ (U : Type u) (M : Model U), M.toNMatrix.Entails ∅ A := by
  constructor
  · intro h U M w hw _
    obtain ⟨v, rfl⟩ := (M.isValuation_iff w).mp hw
    exact h U M v
  · intro h U M v
    exact h U M _ (M.isValuation_denote v) (fun _ hp ↦ False.elim hp)

/-- Satisfiability is designation by some valuation in an associated matrix. -/
theorem satisfiable_iff (A : Formula) :
    Satisfiable.{u} A ↔ ∃ (U : Type u) (M : Model U) (w : Formula → U),
      M.toNMatrix.IsValuation w ∧ w A ∈ M.toNMatrix.designated := by
  constructor
  · rintro ⟨U, M, v, hv⟩
    exact ⟨U, M, _, M.isValuation_denote v, hv⟩
  · rintro ⟨U, M, w, hw, h⟩
    obtain ⟨v, rfl⟩ := (M.isValuation_iff w).mp hw
    exact ⟨U, M, v, h⟩

/-- In this four-element model, the first bit gives the truth status. Negation
clears the second bit. Identity compares both bits and returns a pair. -/
def twoBitModel : Model (Bool × Bool) where
  nonempty := inferInstance
  designated := {x | x.1 = true}
  neg x := (!x.1, false)
  imp x y := (!x.1 || y.1, false)
  ident x y := (decide (x = y), false)
  neg_mem x := by simp
  imp_mem x y := by simp
  ident_mem x y := by simp

/-- Distinct atoms can denote the same proposition. -/
theorem satisfiable_ident_distinct_atoms : Satisfiable.{0} (ident (.var 0) (.var 1)) :=
  ⟨_, twoBitModel, fun _ ↦ (true, true), (twoBitModel.satisfies_ident _ _ _).mpr rfl⟩

/-- Each formula agrees in truth with its self-conjunction, by
`Model.satisfies_biconditional`, `Model.satisfies_conj` and `and_self`. -/
theorem valid_biconditional_conj_self (A : Formula) :
    Valid.{u} (biconditional A (conj A A)) := by
  intro U M v
  rw [M.satisfies_biconditional, M.satisfies_conj, and_self]

/-- Universal truth agreement can hold even when identity fails at a particular
assignment. Here self-conjunction changes the second bit from true to false. -/
theorem valid_biconditional_not_ident :
    Valid.{u} (biconditional (.var 0) (conj (.var 0) (.var 0))) ∧
    ¬ twoBitModel.Satisfies (fun _ ↦ (true, true)) (ident (.var 0) (conj (.var 0) (.var 0))) := by
  refine ⟨valid_biconditional_conj_self _, fun h ↦ ?_⟩
  have he := (twoBitModel.satisfies_ident _ _ _).mp h
  exact (by decide : (true, true) ≠ (true, false)) he

end Cslib.Logic.SCI
