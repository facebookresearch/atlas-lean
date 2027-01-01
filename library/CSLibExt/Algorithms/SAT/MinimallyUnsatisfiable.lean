/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Restriction
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Max

/-!
# A minimally unsatisfiable CNF formula has more clauses than variables

How many clauses does an unsatisfiable formula need? Call a CNF formula minimally unsatisfiable when
it is unsatisfiable while every proper subset of its clauses, taken by position, is satisfiable.
Such a formula has more clauses than variables, the variables being those that occur in it. For
instance the empty clause alone has $1$ clause and $0$ variables, and the formula
$x \wedge (\lnot x \vee y) \wedge \lnot y$ has $3$ clauses and $2$ variables.

**Setting.** The formulas, their variables and their satisfiability are the CNF formulas of this
library: a clause is a list of pairs (variable, sign), a formula is a list of clauses, and a set of
clauses is satisfiable when some assignment of all variables satisfies each of them.

* `card_vars_lt_length`: a minimally unsatisfiable formula has more clauses than variables.

## References

* R. Aharoni and N. Linial, *Minimal non-two-colorable hypergraphs and minimal unsatisfiable
  formulas*, Journal of Combinatorial Theory, Series A 43 (1986).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.MinimallyUnsatisfiable

open Cslib.Logic.LegacyPL Finset

-- The variables of the clauses at the positions of `S`.
private def varsOn (φ : CNF) (S : Finset (Fin φ.length)) : Finset ℕ :=
  S.biUnion fun j => (φ.get j).vars

-- The number of clauses at the positions of `S` minus the number of their variables.
private def defic (φ : CNF) (S : Finset (Fin φ.length)) : ℤ :=
  (#S : ℤ) - #(varsOn φ S)

-- A model of the clauses of a set of positions of largest deficiency extends to a model of all
-- clauses.
private theorem sat_of_max {φ : CNF} {S : Finset (Fin φ.length)}
    (hmax : ∀ S', defic φ S' ≤ defic φ S) (v : ℕ → Bool)
    (hv : ∀ j ∈ S, ∃ x b, (x, b) ∈ φ.get j ∧ v x = b) : CNFSat φ := by
  classical
  let t : {j : Fin φ.length // j ∉ S} → Finset ℕ :=
    fun k => (φ.get k.1).vars \ varsOn φ S
  have hhall : ∀ s : Finset {j : Fin φ.length // j ∉ S}, #s ≤ #(s.biUnion t) := by
    intro s
    set R := s.map (Function.Embedding.subtype _) with hR
    have hRS : Disjoint S R := by
      rw [disjoint_left]
      intro j hjS hjR
      obtain ⟨k, -, rfl⟩ := mem_map.1 hjR
      exact k.2 hjS
    have hsub : varsOn φ (S ∪ R) ⊆ varsOn φ S ∪ s.biUnion t := by
      intro x hx
      simp only [varsOn, mem_biUnion, mem_union] at hx
      obtain ⟨j, hj, hxj⟩ := hx
      by_cases hxS : x ∈ varsOn φ S
      · exact mem_union_left _ hxS
      · rcases hj with hj | hj
        · exact absurd (mem_biUnion.2 ⟨j, hj, hxj⟩) hxS
        · obtain ⟨k, hk, rfl⟩ := mem_map.1 hj
          exact mem_union_right _ (mem_biUnion.2 ⟨k, hk, mem_sdiff.2 ⟨hxj, hxS⟩⟩)
    have h1 := hmax (S ∪ R)
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    simp only [defic] at h1
    have hcR : #R = #s := card_map _
    rw [card_union_of_disjoint hRS] at h1
    push_cast at h1
    omega
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hhall
  refine ⟨fun x => if x ∈ varsOn φ S then v x else
    decide (∃ k : {j : Fin φ.length // j ∉ S}, f k = x ∧ (x, true) ∈ φ.get k.1), fun C hC => ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hC
  by_cases hjS : j ∈ S
  · obtain ⟨x, b, hxb, hvx⟩ := hv j hjS
    have hxS : x ∈ varsOn φ S := mem_biUnion.2 ⟨j, hjS, CNFClause.mem_vars.2 ⟨b, hxb⟩⟩
    exact ⟨x, b, hxb, by simp only [hxS, ite_true, hvx]⟩
  · set k : {j : Fin φ.length // j ∉ S} := ⟨j, hjS⟩
    have hk := mem_sdiff.1 (hft k)
    obtain ⟨b, hyb⟩ := CNFClause.mem_vars.1 hk.1
    by_cases htrue : (f k, true) ∈ φ.get j
    · exact ⟨f k, true, htrue, by simp only [hk.2, ite_false]; exact decide_eq_true ⟨k, rfl, htrue⟩⟩
    · have hb : b = false := by
        cases b
        · rfl
        · exact absurd hyb htrue
      subst hb
      refine ⟨f k, false, hyb, ?_⟩
      simp only [hk.2, ite_false]
      refine decide_eq_false ?_
      rintro ⟨k', hk', hk't⟩
      rw [hf hk'] at hk't
      exact htrue hk't

/-- **A CNF formula that is unsatisfiable, while every proper subset of its clauses, taken by
position, is satisfiable, has more clauses than variables.** For a CNF formula $\varphi$ that no
assignment satisfies, and such that for every set $S$ of positions of $\varphi$ other than the set
of all positions some assignment satisfies the clauses at the positions of $S$, the number of
variables that occur in $\varphi$ is less than the number of its clauses.

Source: in substance, R. Aharoni and N. Linial, *Minimal non-two-colorable hypergraphs and
minimal unsatisfiable formulas*, Journal of Combinatorial Theory, Series A 43 (1986), where the
statement is credited to M. Tarsi. Derived here: this statement. -/
theorem card_vars_lt_length {φ : CNF} (hunsat : ¬ CNFSat φ)
    (hmin : ∀ S : Finset (Fin φ.length), S ≠ univ →
      ∃ v : ℕ → Bool, ∀ j ∈ S, ∃ x b, (x, b) ∈ φ.get j ∧ v x = b) :
    φ.vars.card < φ.length := by
  classical
  obtain ⟨S, -, hS⟩ := exists_max_image (univ : Finset (Finset (Fin φ.length))) (defic φ)
    univ_nonempty
  have hmax : ∀ S', defic φ S' ≤ defic φ S := fun S' => hS S' (mem_univ _)
  have hSu : S = univ := by
    by_contra h
    obtain ⟨v, hv⟩ := hmin S h
    exact hunsat (sat_of_max hmax v hv)
  subst hSu
  have hpos : 1 ≤ defic φ univ := by
    by_contra h
    have h0 : defic φ ∅ = 0 := by simp [defic, varsOn]
    exact hunsat (sat_of_max (S := ∅) (fun S' => (hmax S').trans (by omega)) (fun _ => true)
      (by simp))
  have hvars : varsOn φ univ = φ.vars := by
    ext x
    simp only [varsOn, mem_biUnion, mem_univ, true_and, CNFClause.mem_vars, CNF.mem_vars]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨φ.get j, List.get_mem φ j, hj⟩
    · rintro ⟨C, hC, hxC⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hC
      exact ⟨j, hxC⟩
  rw [← hvars]
  simp only [defic, card_univ, Fintype.card_fin] at hpos
  omega

end Cslib.Algorithms.SAT.MinimallyUnsatisfiable
