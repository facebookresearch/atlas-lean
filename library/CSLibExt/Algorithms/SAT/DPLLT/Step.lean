/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.AbstractDPLL.Step
public import CSLibExt.Algorithms.SAT.DPLLT.TheorySolver
public import Mathlib.ModelTheory.Complexity

/-!
# Abstract DPLL modulo theories

Use a language `L` already extended by free constants, and take `T` in that language.
For example, one can lift the original theory along `L₀.lhomWithConstants ℕ`.
Number the ground atoms occurring in a problem by distinct natural numbers. With a
countable supply of free constants the unused indices can name fresh atomic equalities.
Only the indexed atoms need names.
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.DPLLT

open FirstOrder Cslib.Logic.LegacyPL AbstractDPLL

universe u v

variable {L : Language.{u, v}} (T : L.Theory)

section Clauses

variable (atoms : ℕ → L.Sentence)

/-- The disjunction of the signed sentences in a clause, with false for the empty clause. -/
def clauseSentence (c : CNFClause) : L.Sentence :=
  (c.map (literalSentence atoms)).foldr (· ⊔ ·) ⊥

/-- Extend the theory by the sentences denoted by every clause of the finite database. -/
def theoryWithClauses (F : Finset CNFClause) : L.Theory :=
  T ∪ clauseSentence atoms '' (F : Set CNFClause)

open scoped Classical in
/-- A structure realizes a clause exactly when the truth values of its numbered sentences
satisfy that clause in the Boolean semantics. -/
theorem realize_clauseSentence_iff (M : Type*) [L.Structure M] (c : CNFClause) :
    M ⊨ clauseSentence atoms c ↔ c.Satisfies (fun i => decide (M ⊨ atoms i)) := by
  unfold clauseSentence Language.Sentence.Realize Language.Formula.Realize
  rw [Language.BoundedFormula.realize_foldr_sup]
  simp only [List.mem_map, exists_exists_and_eq_and, CNFClause.satisfies_def]
  apply exists_congr
  rintro ⟨i, b⟩
  apply and_congr_right
  intro _
  change M ⊨ literalSentence atoms (i, b) ↔ decide (M ⊨ atoms i) = b
  cases b <;> simp [literalSentence]

/-- A model of the enlarged theory is a model of the background theory realizing
every clause in the database. -/
theorem model_theoryWithClauses_iff (M : Type*) [L.Structure M] (F : Finset CNFClause) :
    M ⊨ theoryWithClauses T atoms F ↔ M ⊨ T ∧ ∀ c ∈ F, M ⊨ clauseSentence atoms c := by
  rw [theoryWithClauses, Language.Theory.model_union_iff]
  simp [Language.Theory.model_iff]

/-- Propositional entailment over partial assignments suffices for entailment in
every model of the theory and database. -/
theorem models_clauseSentence_of_entails {F : Finset CNFClause} {c : CNFClause}
    (h : AbstractDPLL.Entails F c) : theoryWithClauses T atoms F ⊨ᵇ clauseSentence atoms c := by
  classical
  apply Language.Theory.models_sentence_iff.mpr
  intro M
  have sat (d : CNFClause) : M ⊨ clauseSentence atoms d ↔
      SatisfiesClause (fun i => some (decide (M ⊨ atoms i))) d := by
    simp [realize_clauseSentence_iff, SatisfiesClause]
  apply (sat c).mpr
  apply h
  intro d hd
  exact (sat d).mp (((model_theoryWithClauses_iff T atoms M F).mp M.is_model).2 d hd)

/-- A database of unit clauses has the same models as adding its literals directly. -/
theorem model_singletons_iff (M : Type*) [L.Structure M] (input : Finset (ℕ × Bool)) :
    M ⊨ theoryWithClauses T atoms (input.image (fun l => [l])) ↔
      M ⊨ theoryWithLiterals T atoms input := by
  rw [model_theoryWithClauses_iff, theoryWithLiterals, Language.Theory.model_union_iff]
  simp only [Language.Theory.model_iff, Finset.forall_mem_image, Set.forall_mem_image,
    Finset.mem_coe, clauseSentence, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    Language.Sentence.realize_sup, Language.Sentence.not_realize_bot, or_false]

/-- Inserting a theory consequence preserves exactly the nonempty models of the
database together with the background theory. -/
theorem model_theoryWithClauses_insert_iff {F : Finset CNFClause} {c : CNFClause}
    (h : theoryWithClauses T atoms F ⊨ᵇ clauseSentence atoms c)
    (M : Type*) [L.Structure M] [Nonempty M] :
    M ⊨ theoryWithClauses T atoms (insert c F) ↔ M ⊨ theoryWithClauses T atoms F := by
  simp only [model_theoryWithClauses_iff, Finset.mem_insert, forall_eq_or_imp]
  refine ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, ?_, e.2⟩⟩
  have : M ⊨ theoryWithClauses T atoms F := (model_theoryWithClauses_iff T atoms M F).mpr e
  exact h.realize_sentence M

/-- A sound and conflict-complete solver supplies the separate decision procedure for
satisfiability of finite conjunctions of signed sentences via
`TheorySolver.check_eq_consistent_iff`. -/
@[instance_reducible]
def TheorySolver.decidableConjunctions (solver : TheorySolver) (hs : solver.Sound T atoms)
    (hc : solver.Complete T atoms) :
    DecidablePred (fun input => (theoryWithLiterals T atoms input).IsSatisfiable) :=
  fun input => decidable_of_iff (solver.check input = .consistent)
    (solver.check_eq_consistent_iff T atoms hs hc input)

end Clauses

variable (names : ℕ ↪ {φ : L.Sentence // φ.IsAtomic})

local notation "A" => (Subtype.val ∘ names)

/-- One DPLL modulo theories step on the states of `AbstractDPLL`. Each index names a
distinct ground atom in the expanded language. Conflicts, unit clauses and undefined
literals use only the partial trail. Theory entailment ranges over nonempty first-order
models. No decision procedure is needed to state the relation.

The basic system (`full = false`) permits decision, failure, unit propagation,
theory propagation and theory backjump. The full system additionally permits theory
learning, theory forgetting and restart.

Source: R. Nieuwenhuis, A. Oliveras and C. Tinelli, "Solving SAT and SAT modulo theories:
from an abstract Davis–Putnam–Logemann–Loveland procedure to DPLL(T)", *Journal of the ACM*
53(6):937–977, 2006, <https://www.cs.upc.edu/~roberto/papers/JACM2006.pdf>, Section 3.1:
ground formulas over the signature of $T$ with free constants, and theories whose ground-literal
satisfiability is decidable; Section 3.3: Definition 3.2 (T-Learn, T-Forget, T-Backjump),
Definition 3.3 (TheoryPropagate); Section 3.4: Definitions 3.4 and 3.5 (not read; unverified) -/
inductive Step (full : Bool) : State → State → Prop where
  /-- Choose either sign of a fresh atom occurring in the database. -/
  | decide {M : Trail} {F : Finset CNFClause} {l : ℕ × Bool}
      (occurs : ∃ c ∈ F, l.1 ∈ c.vars) (free : l.1 ∉ M.entries.map (fun e => e.1.1)) :
      Step full (.active M F) (.active (M.push l true free) F)
  /-- A falsified clause on a trail with no decisions permits failure. -/
  | fail {M : Trail} {F : Finset CNFClause} {c : CNFClause}
      (hc : c ∈ F) (conflict : M.Falsifies c) (plain : ∀ e ∈ M.entries, e.2 = false) :
      Step full (.active M F) .fail
  /-- Propagate an undefined literal if every other literal of a current clause is false. -/
  | unitPropagate {M : Trail} {F : Finset CNFClause} {c : CNFClause} {l : ℕ × Bool}
      (hc : c ∈ F) (hl : l ∈ c) (rest : M.Falsifies (c.filter (· != l)))
      (free : l.1 ∉ M.entries.map (fun e => e.1.1)) :
      Step full (.active M F) (.active (M.push l false free) F)
  /-- Propagate an undefined database atom with the sign entailed by the trail modulo T. -/
  | theoryPropagate {M : Trail} {F : Finset CNFClause} {l : ℕ × Bool}
      (entails : theoryWithLiterals T A (M.entries.map Prod.fst).toFinset ⊨ᵇ literalSentence A l)
      (occurs : ∃ c ∈ F, l.1 ∈ c.vars) (free : l.1 ∉ M.entries.map (fun e => e.1.1)) :
      Step full (.active M F) (.active (M.push l false free) F)
  /-- At a conflict, cut just before a decision. Propagate a fresh literal on the retained
  prefix using a theory consequence whose remaining literals are false there. The atom must
  occur in the database or the old trail. -/
  | backjump {M K : Trail} {F : Finset CNFClause} {c reason : CNFClause}
      {d l : ℕ × Bool} {suffix : List ((ℕ × Bool) × Bool)}
      (split : M.entries = K.entries ++ (d, true) :: suffix)
      (hc : c ∈ F) (conflict : M.Falsifies c)
      (entails : theoryWithClauses T A F ⊨ᵇ clauseSentence A reason)
      (hl : l ∈ reason) (rest : K.Falsifies (reason.filter (· != l)))
      (free : l.1 ∉ K.entries.map (fun e => e.1.1))
      (occurs : (∃ b ∈ F, l.1 ∈ b.vars) ∨ l.1 ∈ M.entries.map (fun e => e.1.1)) :
      Step full (.active M F) (.active (K.push l false free) F)
  /-- Insert an entailed clause using only atoms from the trail or database. -/
  | learn {M : Trail} {F : Finset CNFClause} {c : CNFClause} (enabled : full = true)
      (known : ∀ x ∈ c.vars, (∃ b ∈ F, x ∈ b.vars) ∨ x ∈ M.entries.map (fun e => e.1.1))
      (entails : theoryWithClauses T A F ⊨ᵇ clauseSentence A c) :
      Step full (.active M F) (.active M (insert c F))
  /-- Remove a clause entailed modulo T by the retained database. -/
  | forget {M : Trail} {F : Finset CNFClause} {c : CNFClause} (enabled : full = true)
      (entails : theoryWithClauses T A F ⊨ᵇ clauseSentence A c) :
      Step full (.active M (insert c F)) (.active M F)
  /-- Clear the trail while keeping the database. -/
  | restart {M : Trail} {F : Finset CNFClause} (enabled : full = true) :
      Step full (.active M F) (.active Trail.empty F)

variable {T names} in
/-- Each basic step is also a step in the full system. -/
theorem Step.toFull {s t : State} (h : Step T names false s t) : Step T names true s t := by
  cases h with
  | decide occ free => exact .decide occ free
  | fail hc conflict plain => exact .fail hc conflict plain
  | unitPropagate hc hl rest free => exact .unitPropagate hc hl rest free
  | theoryPropagate ent occ free => exact .theoryPropagate ent occ free
  | backjump cut hc f ent hl rest free occ => exact .backjump cut hc f ent hl rest free occ
  | learn enabled | forget enabled | restart enabled => cases enabled

/-- Every basic propositional step is a basic theory step, and every propositional step
with learning and restart enabled is a full theory step, for the same indexed clauses. -/
theorem Step.of_abstractDPLL {full : Bool} {s t : State}
    (h : AbstractDPLL.Step (if full then .learningWithRestart else .basic) s t) :
    Step T names full s t := by
  cases h with
  | decide occ free => exact .decide occ free
  | fail hc conflict plain => exact .fail hc conflict plain
  | unitPropagate hc hl rest free => exact .unitPropagate hc hl rest free
  | backjump cut hc f ent hl rest free occ =>
    exact .backjump cut hc f (models_clauseSentence_of_entails T A ent) hl rest free occ
  | learn enabled known ent =>
    exact .learn (by cases full <;> simp_all) known (models_clauseSentence_of_entails T A ent)
  | forget enabled ent =>
    exact .forget (by cases full <;> simp_all) (models_clauseSentence_of_entails T A ent)
  | restart enabled => exact .restart (by cases full <;> simp_all)

variable {T names} in
/-- In either system a step between active states preserves the nonempty models of the
database together with the background theory. This compares clauses alone, ignoring the
trail. -/
theorem Step.models_iff {full : Bool} {M K : Trail} {F H : Finset CNFClause}
    (h : Step T names full (.active M F) (.active K H)) (N : Type*) [L.Structure N] [Nonempty N] :
    N ⊨ theoryWithClauses T A F ↔ N ⊨ theoryWithClauses T A H := by
  cases h with
  | learn _ _ ent => exact (model_theoryWithClauses_insert_iff T A ent N).symm
  | forget _ ent => exact model_theoryWithClauses_insert_iff T A ent N
  | _ => rfl

end Cslib.Algorithms.SAT.DPLLT
