/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueriesConstants
public import CSLibExt.Databases.QueryAnsweringSpecialRelations
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.PNat.Defs
public import Mathlib.ModelTheory.Bundled
import Mathlib.Data.List.OfFn

/-! # Entailment of Boolean conjunctive queries in arbitrary and finite models -/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

/-- A Boolean conjunctive query binds `k` variables and conjoins its body atoms. An atom
is a symbol index and a nonempty list of variable indices below `k`. Its argument count
determines the arity of the symbol. There is no equality or constant syntax. Variables
may repeat or be unused, and the body may be empty. -/
structure BooleanQuery where
  /-- Number of existentially bound variables, indexed from zero. -/
  k : ℕ
  /-- The list of atoms in the conjunction. -/
  body : List (ℕ × List ℕ)
  /-- All arities are positive and all variables are bound. -/
  valid : ∀ a ∈ body, 0 < a.2.length ∧ ∀ i ∈ a.2, i < k

namespace BooleanQuery

/-- A tagged query tree passes the syntax check precisely when the block tag is zero,
all atom tags are one, and each argument list is nonempty and in scope. -/
abbrev WellFormed (t : ℕ × ℕ × List (ℕ × ℕ × List ℕ)) : Prop :=
  t.1 = 0 ∧ ∀ a ∈ t.2.2, a.1 = 1 ∧ 0 < a.2.2.length ∧ ∀ i ∈ a.2.2, i < t.2.1

open Primrec in
/-- Checking a tagged query tree for well-formedness is primitive recursive. -/
theorem wellFormed_primrec : PrimrecPred WellFormed := by
  have atom : PrimrecRel fun (a : ℕ × ℕ × List ℕ) (k : ℕ) =>
      a.1 = 1 ∧ 0 < a.2.2.length ∧ ∀ i ∈ a.2.2, i < k := by
    have args := snd.comp (snd.comp (fst (α := ℕ × ℕ × List ℕ) (β := ℕ)))
    exact PrimrecPred.primrecRel (.and (Primrec.eq.comp (fst.comp fst) (const 1))
      (.and (nat_lt.comp (const 0) (list_length.comp args)) (nat_lt.forall_mem_list.comp args snd)))
  exact .and (Primrec.eq.comp fst (const 0))
    (atom.forall_mem_list.comp (snd.comp snd) (fst.comp snd))

/-- Tagging a Boolean query gives a bijection with the well-formed syntax trees. -/
def taggedEquiv : BooleanQuery ≃ {t // WellFormed t} where
  toFun q := ⟨(0, q.k, q.body.map (fun a => (1, a))), rfl, by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl, q.valid b hb⟩⟩
  invFun t := ⟨t.1.2.1, t.1.2.2.map Prod.snd, by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (t.2.2 b hb).2⟩
  left_inv q := by simp [Function.comp_def]
  right_inv t := by
    apply Subtype.ext
    refine Prod.ext t.2.1.symm (Prod.ext rfl ?_)
    simp only [List.map_map]
    refine Eq.trans ?_ (List.map_id _)
    exact List.map_congr_left fun a ha => Prod.ext (t.2.2 a ha).1.symm rfl

/-- A fixed primitive-recursive coding with primitive-recursive partial decoding.
The query has tag zero, a variable count and a list of atoms. Each atom has tag one,
a symbol index and an argument list. The decoder checks both tags, positive arities
and the variable bounds. -/
instance instPrimcodable : Primcodable BooleanQuery :=
  letI _taggedCodes := Primcodable.subtype wellFormed_primrec
  Primcodable.ofEquiv _ taggedEquiv

/-- Relation symbols are pairs of a positive arity and a natural-number index. There
are no function symbols. Any restrictions on interpretation come from the logic. -/
def signature : QueryAnswering.Signature (ℕ+ × ℕ) where
  arity r := r.1.val
  base := Set.univ
  distinguished := ∅
  covers := by simp
  disjoint := by simp
  distinguished_binary := by simp

/-- All nonempty structures for this signature, with no finiteness restriction. -/
abbrev Model := (∅ : signature.language.Theory).ModelType

/-- Some valuation of the bound variables satisfies every atom in the body. -/
def Holds (M : Model) (q : BooleanQuery) : Prop :=
  ∃ v : Fin q.k → M, ∀ a, ∀ ha : a ∈ q.body,
    M.struc.RelMap (n := a.2.length) ⟨(⟨a.2.length, (q.valid a ha).1⟩, a.1), rfl⟩
      (fun j => v ⟨a.2[j.val], (q.valid a ha).2 _ (List.getElem_mem _)⟩)

/-- The empty conjunction is true in every nonempty model, even with unused binders. -/
theorem holds_empty (M : Model) (k : ℕ) : Holds M ⟨k, [], by simp⟩ := by
  obtain ⟨u⟩ := M.nonempty'
  exact ⟨fun _ => u, by simp⟩

/-- Without any bound variables there can be no positive-arity atom. -/
theorem body_eq_nil_of_zero (q : BooleanQuery) (hk : q.k = 0) : q.body = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨h, hall⟩ := q.valid a ha
  have := hall _ (List.getElem_mem h)
  omega

/-- Interpret a database on the naturals. The table number pairs arity with the
symbol index. Only rows of that arity are tested. -/
def tableModel (D : DB) : Model := by
  letI tables : signature.language.Structure ℕ :=
    { funMap := fun f => Empty.elim f
      RelMap := fun {n} r xs => List.ofFn xs ∈ D (Nat.pair n r.val.2) }
  exact FirstOrder.Language.Theory.ModelType.of _ ℕ

/-- A constant-free database query with empty head, using the same pairing of arity
and symbol index as `tableModel`. -/
def toCQ (q : BooleanQuery) : CQ :=
  ⟨[], q.body.map fun a => (Nat.pair a.2.length a.1, a.2)⟩

/-- In a table interpretation, a Boolean query holds exactly when the empty tuple
is an answer under the embedding `WithConstants.ofCQ`. Empty bodies and unused
variables are allowed. -/
theorem holds_tableModel_iff (D : DB) (q : BooleanQuery) :
    Holds (tableModel D) q ↔ [] ∈ WithConstants.answers D (WithConstants.ofCQ q.toCQ) := by
  rw [WithConstants.answers_ofCQ, mem_answers]
  constructor
  · rintro ⟨v, hv⟩
    change Fin q.k → ℕ at v
    let f : ℕ → ℕ := fun i => if hi : i < q.k then v ⟨i, hi⟩ else 0
    refine ⟨f, ?_, rfl⟩
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    change a.2.map f ∈ D (Nat.pair a.2.length a.1)
    rw [← List.ofFn_getElem_eq_map]
    have h : List.ofFn (fun j : Fin a.2.length =>
        v ⟨a.2[j.val], (q.valid a ha).2 _ (List.getElem_mem _)⟩) ∈ D (Nat.pair a.2.length a.1) :=
      hv a ha
    simpa only [f, dite_eq_left ((q.valid a ha).2 _ (List.getElem_mem _))] using h
  · rintro ⟨f, hf, _⟩
    refine ⟨fun i => f i.val, fun a ha => ?_⟩
    change List.ofFn (fun j : Fin a.2.length => f a.2[j.val]) ∈ D (Nat.pair a.2.length a.1)
    rw [List.ofFn_getElem_eq_map]
    exact hf _ (List.mem_map.mpr ⟨a, ha, rfl⟩)

variable {S : Type*} (admissible : Model → Prop) (sat : Model → S → Prop)

/-- **Conjunctive query entailment.** For a logic with sentences `S`, admissibility
predicate `admissible` and satisfaction relation `sat`, a sentence entails a Boolean
query if every admissible nonempty model of the sentence satisfies the query.
With `finite = true` only finite models are considered. With `finite = false` the
domain may have any cardinality.

The conventions for empty bodies and zero variables, the coding of the decision
problems and the fixed-query restriction are specified here.

Source: [B. Bednarczyk and E. Kieroński, *Guarded Fragments Meet Dynamic Logic:
The Story of Regular Guards* (KR 2025, Section 2, pp. 90–91, and Section 5,
pp. 96–97)][bednarczyk2025rgf] (not read; unverified)
-/
def Entails (finite : Bool) (s : S) (q : BooleanQuery) : Prop :=
  ∀ M, admissible M → (finite = true → Finite M) → sat M s → Holds M q

/-- Entailment fails exactly when some admissible model of the sentence
falsifies the query, with the model required to be finite for finite entailment. -/
theorem not_entails_iff (finite : Bool) (s : S) (q : BooleanQuery) :
    ¬ Entails admissible sat finite s q ↔
      ∃ M, admissible M ∧ (finite = true → Finite M) ∧ sat M s ∧ ¬ Holds M q := by
  unfold Entails
  push Not
  rfl

variable [Primcodable S]

/-- The general or finite entailment problem on natural numbers coding pairs of
a sentence and a Boolean query. Pairing uses the logic's fixed sentence coding and
the tagged query coding. Numbers outside the range of this encoding are rejected. -/
def problem (finite : Bool) (n : ℕ) : Prop :=
  ∃ p : S × BooleanQuery, Encodable.encode p = n ∧ Entails admissible sat finite p.1 p.2

/-- For fixed `q`, only the sentence varies. Its code is accepted exactly when the
sentence entails `q` under the chosen model restriction. -/
def fixedProblem (finite : Bool) (q : BooleanQuery) (n : ℕ) : Prop :=
  ∃ s : S, Encodable.encode s = n ∧ Entails admissible sat finite s q

/-- Fixing the second component of the pair gives the corresponding problem on
sentence codes, for both general and finite entailment. -/
theorem fixedProblem_iff (finite : Bool) (s : S) (q : BooleanQuery) :
    fixedProblem admissible sat finite q (Encodable.encode s) ↔
      problem admissible sat finite (Encodable.encode (s, q)) := by
  simp [problem, fixedProblem, Encodable.encode_injective.eq_iff]

end BooleanQuery

end Cslib.Databases.ConjunctiveQueries
