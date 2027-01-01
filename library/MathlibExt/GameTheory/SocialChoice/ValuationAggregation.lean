/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs

/-!
# Valuation aggregation in Post's many-valued logic

Pauly and van Hees's model of judgement aggregation. Propositions are formulas over a type of
atoms built with negation and conjunction; a valuation gives every atom one of the truth values
`0, …, t - 1` and extends to formulas, negation adding `1` modulo `t` and conjunction taking the
minimum (Post's many-valued logic). An aggregation function maps every profile of the
individuals' valuations to a collective valuation, and the conditions on it (independence of
irrelevant alternatives, responsiveness, anonymity, systematicity, weak responsiveness and
dictatorship) and the agenda condition of atomic closure are the propositions recorded by
`valuationAggregationPredicates`.

## Main definitions

* `Formula`, `literal`, `atoms`, `Valuation`, `Profile`, `evaluate`, `Agenda`, `atomicAgenda`:
  the language, valuations and agendas.
* `valuationAggregationPredicates`: the seven conditions, each given by its defining
  equivalence.

## References

* M. Pauly and M. van Hees, *Logical Constraints on Judgement Aggregation*, Journal of
  Philosophical Logic 35(6) (2006), 569–585, Sections 3 and 4.
-/

@[expose] public section

universe u

namespace MathlibExt.GameTheory.PostLogic

/-- Syntactic formulas with primitive cyclic negation and conjunction. -/
inductive Formula (Atom : Type u) where
  | atom : Atom → Formula Atom
  | neg : Formula Atom → Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom

/-- The literal obtained by applying `k` negations to atom `p`. -/
def literal {Atom : Type u} (p : Atom) : ℕ → Formula Atom
  | 0 => .atom p
  | k + 1 => .neg (literal p k)

/-- The atoms occurring in a formula. -/
def atoms {Atom : Type u} : Formula Atom → Set Atom
  | .atom p => {p}
  | .neg φ => atoms φ
  | .conj φ ψ => atoms φ ∪ atoms ψ

/-- An arbitrary assignment of one of the `t` truth values to each atom. -/
abbrev Valuation (Atom : Type u) (t : ℕ) := Atom → Fin t

/-- A profile of valuations for an electorate of size `n`. -/
abbrev Profile (Atom : Type u) (n t : ℕ) := Fin n → Valuation Atom t

/-- Extend an atomic valuation by successor modulo `t` and minimum. -/
def evaluate {Atom : Type u} {t : ℕ} (ht : 2 ≤ t) (v : Valuation Atom t) :
    Formula Atom → Fin t
  | .atom p => v p
  | .neg φ => ⟨((evaluate ht v φ).val + 1) % t,
      Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 2) ht)⟩
  | .conj φ ψ => min (evaluate ht v φ) (evaluate ht v ψ)

/-- A nonempty set of syntactic formulas. -/
abbrev Agenda (Atom : Type u) := {Y : Set (Formula Atom) // Y.Nonempty}

/-- The atoms whose atomic formulas belong to the agenda. -/
def atomicAgenda {Atom : Type u} (Y : Agenda Atom) : Set Atom :=
  {p | Formula.atom p ∈ Y.val}

/-- A record of seven propositions, labelled atomic closure of the agenda, independence of
irrelevant alternatives, responsiveness, anonymity, systematicity, weak responsiveness and
dictatorship; the record itself imposes no condition on them. -/
structure AggregationPredicates where
  /-- The proposition labelled atomic closure of the agenda. -/
  atomicallyClosed : Prop
  /-- The proposition labelled independence of irrelevant alternatives. -/
  independent : Prop
  /-- The proposition labelled responsiveness. -/
  responsive : Prop
  /-- The proposition labelled anonymity. -/
  anonymous : Prop
  /-- The proposition labelled systematicity. -/
  systematic : Prop
  /-- The proposition labelled weak responsiveness. -/
  weaklyResponsive : Prop
  /-- The proposition labelled dictatorship. -/
  dictatorship : Prop

/-- **Valuation aggregation in Post's many-valued logic.** For a nonempty finite
 electorate, arbitrary atoms, `t ≥ 2` truth values, a nonempty syntactic agenda,
 and an unrestricted aggregation function, specify atomic closure, independence
 of irrelevant alternatives, responsiveness, anonymity, systematicity, weak
 responsiveness, and dictatorship by their defining equivalences.

 Valuations extend by cyclic successor modulo `t` and minimum. Literals have any
 natural number of negations; different literals involve distinct atoms.
 Responsiveness allows separate profile witnesses for each literal. Atomic
 closure includes conjunctions of a literal with itself. Systematicity uses one
 decision method for every profile and agenda formula, and dictatorship uses
 one fixed individual. No finiteness or two-atom assumption is imposed on atoms.

 Source: M. Pauly and M. van Hees, *Logical Constraints on Judgement Aggregation*,
 Journal of Philosophical Logic 35(6) (2006), 569–585,
 https://doi.org/10.1007/s10992-005-9011-x, Sections 3–4. -/
def valuationAggregationPredicates {Atom : Type u} (n t : ℕ)
    (_hn : 1 ≤ n) (ht : 2 ≤ t) (Y : Agenda Atom)
    (A : Profile Atom n t → Valuation Atom t) :
    { P : AggregationPredicates //
      (P.atomicallyClosed ↔
        (∀ φ ∈ Y.val, ∀ p ∈ atoms φ, p ∈ atomicAgenda Y) ∧
        (∀ p ∈ atomicAgenda Y, ∀ k : ℕ, k < t → literal p k ∈ Y.val) ∧
        (∀ (p q : Atom) (k m : ℕ), literal p k ∈ Y.val → literal q m ∈ Y.val →
          Formula.conj (literal p k) (literal q m) ∈ Y.val)) ∧
      (P.independent ↔
        ∀ φ ∈ Y.val, ∀ v w : Profile Atom n t,
          (∀ i, evaluate ht (v i) φ = evaluate ht (w i) φ) →
          evaluate ht (A v) φ = evaluate ht (A w) φ) ∧
      (P.responsive ↔
        ∃ (p q : Atom) (k m : ℕ), p ≠ q ∧
          literal p k ∈ Y.val ∧ literal q m ∈ Y.val ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal p k)).val = 0) ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal p k)).val ≠ 0) ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal q m)).val = 0) ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal q m)).val ≠ 0)) ∧
      (P.anonymous ↔
        ∀ (σ : Equiv.Perm (Fin n)) (v : Profile Atom n t), ∀ φ ∈ Y.val,
          evaluate ht (A v) φ = evaluate ht (A (fun i => v (σ i))) φ) ∧
      (P.systematic ↔
        ∃ D : (Fin n → Fin t) → Fin t, ∀ v : Profile Atom n t, ∀ φ ∈ Y.val,
          evaluate ht (A v) φ = D (fun i => evaluate ht (v i) φ)) ∧
      (P.weaklyResponsive ↔
        ∃ (v w : Profile Atom n t) (φ : Formula Atom), φ ∈ Y.val ∧
          evaluate ht (A v) φ ≠ evaluate ht (A w) φ) ∧
      (P.dictatorship ↔
        ∃ i : Fin n, ∀ v : Profile Atom n t, ∀ φ ∈ Y.val,
          evaluate ht (A v) φ = evaluate ht (v i) φ) } :=
  ⟨{ atomicallyClosed :=
        (∀ φ ∈ Y.val, ∀ p ∈ atoms φ, p ∈ atomicAgenda Y) ∧
        (∀ p ∈ atomicAgenda Y, ∀ k : ℕ, k < t → literal p k ∈ Y.val) ∧
        (∀ (p q : Atom) (k m : ℕ), literal p k ∈ Y.val → literal q m ∈ Y.val →
          Formula.conj (literal p k) (literal q m) ∈ Y.val),
      independent :=
        ∀ φ ∈ Y.val, ∀ v w : Profile Atom n t,
          (∀ i, evaluate ht (v i) φ = evaluate ht (w i) φ) →
          evaluate ht (A v) φ = evaluate ht (A w) φ,
      responsive :=
        ∃ (p q : Atom) (k m : ℕ), p ≠ q ∧
          literal p k ∈ Y.val ∧ literal q m ∈ Y.val ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal p k)).val = 0) ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal p k)).val ≠ 0) ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal q m)).val = 0) ∧
          (∃ v : Profile Atom n t, (evaluate ht (A v) (literal q m)).val ≠ 0),
      anonymous :=
        ∀ (σ : Equiv.Perm (Fin n)) (v : Profile Atom n t), ∀ φ ∈ Y.val,
          evaluate ht (A v) φ = evaluate ht (A (fun i => v (σ i))) φ,
      systematic :=
        ∃ D : (Fin n → Fin t) → Fin t, ∀ v : Profile Atom n t, ∀ φ ∈ Y.val,
          evaluate ht (A v) φ = D (fun i => evaluate ht (v i) φ),
      weaklyResponsive :=
        ∃ (v w : Profile Atom n t) (φ : Formula Atom), φ ∈ Y.val ∧
          evaluate ht (A v) φ ≠ evaluate ht (A w) φ,
      dictatorship :=
        ∃ i : Fin n, ∀ v : Profile Atom n t, ∀ φ ∈ Y.val,
          evaluate ht (A v) φ = evaluate ht (v i) φ },
    Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

end MathlibExt.GameTheory.PostLogic
