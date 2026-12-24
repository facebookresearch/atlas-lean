/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Insert

/-!
# Deep inference in the calculus of structures

The systems KS, SKS, KSg and SKSg of the ATLAS roadmap page
*The deep-inference system SKS in the calculus of structures* share one syntax of derivations.
Structural equality is distinct from syntactic equality. Every derivation preserves truth
under each valuation of atoms and formula variables.
-/

public section

namespace Cslib.Logic.PL.DeepInference

/-- Formulas have two units, signed atoms, signed formula variables and two binary connectives.
Atom and variable names range independently over the natural numbers. A true sign is positive. -/
inductive Formula where
  | top
  | bot
  | atom (name : ℕ) (positive : Bool)
  | var (name : ℕ) (positive : Bool)
  | conj (left right : Formula)
  | disj (left right : Formula)
  deriving DecidableEq

open Formula

/-- De Morgan duality exchanges units and connectives and reverses both kinds of signs. -/
def Formula.dual : Formula → Formula
  | top => bot
  | bot => top
  | atom i b => atom i (!b)
  | var i b => var i (!b)
  | conj A B => disj A.dual B.dual
  | disj A B => conj A.dual B.dual

namespace Formula

@[simp] theorem dual_top : top.dual = bot := by rfl
@[simp] theorem dual_bot : bot.dual = top := by rfl
@[simp] theorem dual_atom (i b) : (atom i b).dual = atom i (!b) := by rfl
@[simp] theorem dual_var (i b) : (var i b).dual = var i (!b) := by rfl
@[simp] theorem dual_conj (P Q) : (conj P Q).dual = disj P.dual Q.dual := by rfl
@[simp] theorem dual_disj (P Q) : (disj P Q).dual = conj P.dual Q.dual := by rfl

@[simp] theorem dual_dual (A : Formula) : A.dual.dual = A := by
  induction A <;> simp [*]

/-- The size of a formula is its number of leaves, including units and repeated occurrences. -/
def size : Formula → ℕ
  | conj A B | disj A B => A.size + B.size
  | _ => 1

@[simp] theorem size_top : top.size = 1 := by rfl
@[simp] theorem size_bot : bot.size = 1 := by rfl
@[simp] theorem size_atom (i b) : (atom i b).size = 1 := by rfl
@[simp] theorem size_var (i b) : (var i b).size = 1 := by rfl
@[simp] theorem size_conj (P Q) : (conj P Q).size = P.size + Q.size := by rfl
@[simp] theorem size_disj (P Q) : (disj P Q).size = P.size + Q.size := by rfl

end Formula

/-- A context has exactly one hole, at the root or in either argument of either connective. -/
inductive FormulaContext where
  | hole
  | conjLeft (C : FormulaContext) (B : Formula)
  | conjRight (A : Formula) (C : FormulaContext)
  | disjLeft (C : FormulaContext) (B : Formula)
  | disjRight (A : Formula) (C : FormulaContext)

namespace FormulaContext

/-- Filling the unique hole of a context with a formula leaves all other subtrees unchanged. -/
def fill (A : Formula) : FormulaContext → Formula
  | .hole => A
  | .conjLeft C B => conj (C.fill A) B
  | .conjRight B C => conj B (C.fill A)
  | .disjLeft C B => disj (C.fill A) B
  | .disjRight B C => disj B (C.fill A)

@[simp] theorem fill_hole (P) : hole.fill P = P := by rfl
@[simp] theorem fill_conjLeft (C P Q) : (conjLeft C Q).fill P = conj (C.fill P) Q := by rfl
@[simp] theorem fill_conjRight (C P Q) : (conjRight Q C).fill P = conj Q (C.fill P) := by rfl
@[simp] theorem fill_disjLeft (C P Q) : (disjLeft C Q).fill P = disj (C.fill P) Q := by rfl
@[simp] theorem fill_disjRight (C P Q) : (disjRight Q C).fill P = disj Q (C.fill P) := by rfl

end FormulaContext

/-- Structural equality is the least congruence with associativity and commutativity of both
connectives, neutral elements false for disjunction and true for conjunction, and the equations
$\top \vee \top = \top$ and $\bot \wedge \bot = \bot$. -/
inductive StructuralEq : Formula → Formula → Prop where
  | refl (A) : StructuralEq A A
  | symm {A B} : StructuralEq A B → StructuralEq B A
  | trans {A B D} : StructuralEq A B → StructuralEq B D → StructuralEq A D
  | congr (C : FormulaContext) {A B} : StructuralEq A B → StructuralEq (C.fill A) (C.fill B)
  | orComm (A B) : StructuralEq (disj A B) (disj B A)
  | andComm (A B) : StructuralEq (conj A B) (conj B A)
  | orAssoc (A B D) : StructuralEq (disj (disj A B) D) (disj A (disj B D))
  | andAssoc (A B D) : StructuralEq (conj (conj A B) D) (conj A (conj B D))
  | orBot (A) : StructuralEq (disj A bot) A
  | andTop (A) : StructuralEq (conj A top) A
  | orTop : StructuralEq (disj top top) top
  | andBot : StructuralEq (conj bot bot) bot

/-- The structural rules in atomic and general form, together with switch and medial.
The letters i, w and c denote interaction, weakening and contraction, respectively. -/
inductive Rule where
  | aiDown | awDown | acDown | aiUp | awUp | acUp
  | iDown | wDown | cDown | iUp | wUp | cUp
  | switch | medial
  deriving DecidableEq

/-- Rule instances are ordered pairs of premise and conclusion. Renaming selects any signed
atom for an atomic rule. Substitution selects arbitrary formulas for the schema variables,
with repeated occurrences identical and negative occurrences dualised. -/
inductive Rule.Instance : Rule → Formula → Formula → Prop where
  | aiDown (i b) : Instance .aiDown top (disj (atom i b) (atom i (!b)))
  | awDown (i b) : Instance .awDown bot (atom i b)
  | acDown (i b) : Instance .acDown (disj (atom i b) (atom i b)) (atom i b)
  | aiUp (i b) : Instance .aiUp (conj (atom i b) (atom i (!b))) bot
  | awUp (i b) : Instance .awUp (atom i b) top
  | acUp (i b) : Instance .acUp (atom i b) (conj (atom i b) (atom i b))
  | iDown (A : Formula) : Instance .iDown top (disj A A.dual)
  | wDown (A) : Instance .wDown bot A
  | cDown (A) : Instance .cDown (disj A A) A
  | iUp (A : Formula) : Instance .iUp (conj A A.dual) bot
  | wUp (A) : Instance .wUp A top
  | cUp (A) : Instance .cUp A (conj A A)
  | switch (A B C) : Instance .switch (conj A (disj B C)) (disj (conj A B) C)
  | medial (A B C D) : Instance .medial (disj (conj A B) (conj C D)) (conj (disj A C) (disj B D))

/-- KS consists of atomic identity, weakening and contraction, switch and medial. -/
def ks : Finset Rule := {.aiDown, .awDown, .acDown, .switch, .medial}

theorem ks_def : ks = ({.aiDown, .awDown, .acDown, .switch, .medial} : Finset Rule) := by rfl

/-- SKS extends KS by atomic cut, coweakening and cocontraction. -/
def sks : Finset Rule := insert .aiUp (insert .awUp (insert .acUp ks))

theorem sks_def : sks = insert .aiUp (insert .awUp (insert .acUp ks)) := by rfl

/-- KSg consists of general identity, weakening and contraction and switch. -/
def ksg : Finset Rule := {.iDown, .wDown, .cDown, .switch}

theorem ksg_def : ksg = ({.iDown, .wDown, .cDown, .switch} : Finset Rule) := by rfl

/-- SKSg extends KSg by general cut, coweakening and cocontraction. -/
def sksg : Finset Rule := insert .iUp (insert .wUp (insert .cUp ksg))

theorem sksg_def : sksg = insert .iUp (insert .wUp (insert .cUp ksg)) := by rfl

/-- An analytic system contains neither cut nor coweakening in either form. -/
def Analytic (S : Finset Rule) : Prop :=
  .aiUp ∉ S ∧ .iUp ∉ S ∧ .awUp ∉ S ∧ .wUp ∉ S

theorem analytic_iff {S} : Analytic S ↔ .aiUp ∉ S ∧ .iUp ∉ S ∧ .awUp ∉ S ∧ .wUp ∉ S := Iff.rfl

/-- One step replaces an instance of a premise by its conclusion in the same context,
using a rule of the system. -/
inductive Step (S : Finset Rule) : Formula → Formula → Prop where
  | apply {r A B} (hr : r ∈ S) (h : Rule.Instance r A B) (C : FormulaContext) :
      Step S (C.fill A) (C.fill B)

/-- A derivation alternates structural equalities and rule steps, starting and ending with
an equality. Each equality may be reflexive. -/
inductive Derivation (S : Finset Rule) : Formula → Formula → Type where
  | eq {A B} : StructuralEq A B → Derivation S A B
  | cons {A B D E} : StructuralEq A B → Step S B D → Derivation S D E → Derivation S A E

variable {S : Finset Rule} {A B D E : Formula}

/-- A proof of a formula is a derivation from the truth unit to that formula. -/
abbrev Proof (S : Finset Rule) (A : Formula) := Derivation S top A

/-- The size of a displayed derivation counts all leaf occurrences on all its lines, including
both endpoints of an equality even when they coincide. -/
def Derivation.size : {P Q : Formula} → Derivation S P Q → ℕ
  | P, Q, .eq _ => P.size + Q.size
  | P, _, .cons (B := R) _ _ d => P.size + R.size + d.size

@[simp] theorem Derivation.size_eq (e : StructuralEq A B) :
    (Derivation.eq (S := S) e).size = A.size + B.size := by rfl

@[simp] theorem Derivation.size_cons (e : StructuralEq A B) (s : Step S B D)
    (d : Derivation S D E) : (Derivation.cons e s d).size = A.size + B.size + d.size := by rfl

/-- Classical truth under independent assignments to atom names and formula variable names.
Negative signs complement truth and the connectives have their usual truth tables. -/
def Formula.Holds (v w : ℕ → Prop) : Formula → Prop
  | top => True
  | bot => False
  | atom i b => if b then v i else ¬v i
  | var i b => if b then w i else ¬w i
  | conj P Q => P.Holds v w ∧ Q.Holds v w
  | disj P Q => P.Holds v w ∨ Q.Holds v w

variable (v w : ℕ → Prop)

namespace Formula

@[simp] theorem holds_top : top.Holds v w := by trivial
@[simp] theorem not_holds_bot : ¬bot.Holds v w := by simp [Holds]
@[simp] theorem holds_atom (i b) : (atom i b).Holds v w ↔ if b then v i else ¬v i := by rfl
@[simp] theorem holds_var (i b) : (var i b).Holds v w ↔ if b then w i else ¬w i := by rfl
@[simp] theorem holds_conj (P Q) : (conj P Q).Holds v w ↔ P.Holds v w ∧ Q.Holds v w := by rfl
@[simp] theorem holds_disj (P Q) : (disj P Q).Holds v w ↔ P.Holds v w ∨ Q.Holds v w := by rfl

@[simp] theorem holds_dual (P : Formula) : P.dual.Holds v w ↔ ¬P.Holds v w := by
  induction P with
  | atom i b | var i b => cases b <;> simp
  | conj P Q ihP ihQ => simp [ihP, ihQ]; grind
  | _ => simp [*]

end Formula

private theorem fill_mono (C : FormulaContext) (h : A.Holds v w → B.Holds v w) :
    (C.fill A).Holds v w → (C.fill B).Holds v w := by
  induction C <;> simp only [FormulaContext.fill, Holds] <;> grind

/-- Structurally equal formulas agree in truth under every assignment. -/
theorem StructuralEq.sound (h : StructuralEq A B) : A.Holds v w ↔ B.Holds v w := by
  induction h with
  | congr C _ ih => exact ⟨fill_mono v w C ih.mp, fill_mono v w C ih.mpr⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | refl => exact Iff.rfl
  | _ => simp only [Holds]; grind

/-- A rule step at any depth preserves truth for any subset of the fourteen rules. -/
theorem Step.sound (h : Step S A B) : A.Holds v w → B.Holds v w := by
  cases h with
  | apply _ inst C =>
    apply fill_mono v w C
    cases inst <;> simp <;> grind

/-- In every system of these rules, each valuation satisfying the premise of a derivation
also satisfies its conclusion. -/
theorem Derivation.sound (d : Derivation S A B) : A.Holds v w → B.Holds v w := by
  induction d with
  | eq h => exact (h.sound v w).mp
  | cons e s _ ih => exact fun h => ih (s.sound v w ((e.sound v w).mp h))

/-- A formula proved from the truth unit holds under every assignment. -/
theorem Proof.sound (d : Proof S A) : A.Holds v w :=
  Derivation.sound v w d (holds_top v w)

end Cslib.Logic.PL.DeepInference
