/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Databases.QueryDeterminacy
public import CSLibExt.Databases.TgdEgdChase

/-!
# Implication of full dependencies

The semantic test uses sets of rows, not chase databases: even a single relation may be
infinite. The syntactic test uses the restricted chase on the body of the target and carries
its conclusion along under identifications. Both tests use the same variable indices.
-/

@[expose] public section

namespace Cslib.Databases.TgdEgdChase

open ConjunctiveQueries.WithConstants (Term StructSatisfies)
open Cslib.Decidability (TM2Decidable)

-- A body, the relational part of the head and the equalities in the head.
local notation "RuleCode" => List (List ℕ) × List (List ℕ) × List (ℕ × ℕ)
local notation "Chased" => ChaseDB × List (List ℕ) × List (ℕ × ℕ)

/-- **Implication of full dependencies is decidable.** Use one relation of arity $n$ on the
natural numbers. A dependency has a conjunction of rows as body and a nonempty conjunction of
rows and equalities as head. Entries are variables. Each assignment satisfying the body must
extend to satisfy the head; only body variables may occur in equalities. This is equivalent to
requiring the tuple-generating part, if present, and each equality-generating part separately.
A dependency is full when all head variables occur in the body. It is typed when each variable
has a single column across all rows and each equality stays within a column.

For a set of full premises and a full target, implication over finite relations agrees with
implication over arbitrary relations. Both decision problems for finite input are decidable by
multi-stack machines. Here the binary input codes an arity, a list of premises and a target
using the natural-number product and list encodings. A rule lists body rows, head rows and
pairs of variables. Repetitions are allowed; malformed inputs and nonfull rules are rejected.
Empty bodies, empty premise sets and nullary relations are allowed.

For typed full premises and a typed target, even with existential variables, every chase
terminates and there is a unique terminal result. Implication over arbitrary relations holds
exactly when that result is trivial: its equalities are identities and its head rows can be
mapped into its body while fixing body variables. Chase steps add one missing row or replace
the larger of two equated indices by the smaller throughout the dependency.

Source: [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases* (authors' web edition,
§3.1, pp. 30–31; Definition 9.2.1, p. 198; §10.1, pp. 217–220, Proposition 10.1.1 and
Theorem 10.1.2(1); Theorems 10.2.1 and 10.2.2, pp. 220–221, with the order convention of
§8.4, p. 175)][abiteboul1995foundations]. The book leaves the chase proofs to Exercise 10.8
(p. 236). The argument on p. 219 uses finitely many premises; only the machine inputs here
require finite lists. The coding is a convention here. -/
public theorem_wanted full_dependency_implication :
    let atoms (rows : List (List ℕ)) : List Atom := rows.map fun r ↦ (0, r.map Term.var)
    let tuples (d : RuleCode) : TGD := ⟨atoms d.1, atoms d.2.1⟩
    let equalities (d : RuleCode) : Set EGD :=
      {e | e.body = (tuples d).body ∧ (e.lhs, e.rhs) ∈ d.2.2}
    let valid (n : ℕ) (d : RuleCode) :=
      (∀ r ∈ d.1 ++ d.2.1, r.length = n) ∧ (d.2.1 ≠ [] ∨ d.2.2 ≠ []) ∧
      ∀ p ∈ d.2.2, p.1 ∈ (tuples d).univVars ∧ p.2 ∈ (tuples d).univVars
    let full (d : RuleCode) := (tuples d).exVars = []
    let typed (d : RuleCode) := ∃ col : ℕ → ℕ,
      (∀ r ∈ d.1 ++ d.2.1, ∀ i : Fin r.length, col r[i] = i.val) ∧
      ∀ p ∈ d.2.2, col p.1 = col p.2
    -- Interpret the conjunction first, before splitting it into chase rules.
    let matchesRows (I : Set (List ℕ)) (a : List Atom) (σ : ℕ → ℕ) :=
      StructSatisfies (fun _ ↦ I) ⟨[], a⟩ σ
    let extendsBody (t : TGD) (σ ρ : ℕ → ℕ) := ∀ x ∈ t.univVars, ρ x = σ x
    let holds (I : Set (List ℕ)) (d : RuleCode) :=
      ∀ σ, matchesRows I (tuples d).body σ →
        ∃ ρ, extendsBody (tuples d) σ ρ ∧ matchesRows I (tuples d).head ρ ∧
          ∀ p ∈ d.2.2, ρ p.1 = ρ p.2
    let implies (fin : Bool) (n : ℕ) (Γ : Set RuleCode) (d : RuleCode) :=
      ∀ I : Set (List ℕ), (∀ r ∈ I, r.length = n) → (fin = true → I.Finite) →
        (∀ g ∈ Γ, holds I g) → holds I d
    let premises (n : ℕ) (Γ : Set RuleCode) := ∀ g ∈ Γ, valid n g ∧ full g
    let problem (fin : Bool) (k : ℕ) := ∃ (n : ℕ) (gs : List RuleCode) (d : RuleCode),
      let Γ : Set RuleCode := {g | g ∈ gs}
      Encodable.encode (n, gs, d) = k ∧ premises n Γ ∧ valid n d ∧ full d ∧ implies fin n Γ d
    (∀ (n : ℕ) (d : RuleCode), valid n d → ∀ I : Set (List ℕ), (∀ r ∈ I, r.length = n) →
      (holds I d ↔
        (d.2.1 ≠ [] → ∀ σ, matchesRows I (tuples d).body σ →
          ∃ ρ, extendsBody (tuples d) σ ρ ∧ matchesRows I (tuples d).head ρ) ∧
        ∀ e ∈ equalities d, ∀ σ, matchesRows I e.body σ → σ e.lhs = σ e.rhs)) ∧
    (∀ n Γ d, premises n Γ → valid n d → full d →
      (implies true n Γ d ↔ implies false n Γ d)) ∧
    TM2Decidable (problem true) ∧ TM2Decidable (problem false) ∧
    ∀ n Γ d, premises n Γ → (∀ g ∈ Γ, typed g) → valid n d → typed d →
      -- Only full premises are split into single-row rules, never the existential target.
      let tgds : Set TGD := {t | ∃ g ∈ Γ, t.body = (tuples g).body ∧
        ∃ a ∈ (tuples g).head, t.head = [a]}
      let egds : Set EGD := {e | ∃ g ∈ Γ, e ∈ equalities g}
      let C := (chase tgds egds).val
      let start : Chased := (addFacts (fun _ ↦ ∅) (tuples d).body, d.2)
      let step (s t : Chased) :=
        (∃ a σ, C.tgdStep a σ s.1 t.1 ∧ t.2 = s.2) ∨
        ∃ e σ x y, C.egdActive e σ s.1 ∧ σ e.lhs = Term.var x ∧ σ e.rhs = Term.var y ∧
          let f (z : ℕ) := if z = max x y then min x y else z
          t = (replaceVal (.var (max x y)) (.var (min x y)) s.1,
            s.2.1.map (List.map f), s.2.2.map fun p ↦ (f p.1, f p.2))
      let result (t : Chased) := Relation.ReflTransGen step start t ∧ ¬∃ u, step t u
      let trivialHead (t : Chased) :=
        (∀ p ∈ t.2.2, p.1 = p.2) ∧ ∃ θ : ℕ → ℕ,
          (∀ r ∈ t.1 0, ∀ x, Term.var x ∈ r → θ x = x) ∧
          ∀ r ∈ t.2.1, r.map (Term.var ∘ θ) ∈ t.1 0
      (¬∃ s : ℕ → Chased, s 0 = start ∧ ∀ i, step (s i) (s (i + 1))) ∧
      (∃! t, result t) ∧ ∀ t, result t → (implies false n Γ d ↔ trivialHead t)

end Cslib.Databases.TgdEgdChase
