/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Restriction
public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Satisfiable: no empty clause, and no variable in more clauses than any clause has variables

When are formulas whose variables occur rarely satisfiable? In a CNF formula, a list of clauses,
each a list of literals $x$ or $\neg x$, suppose that every clause contains at least $k$ distinct
variables and that every variable occurs in at most $k$ clauses, for some $k \ge 1$. Then the
formula is satisfiable.

**Setting.** The formulas are those of `CNF` and their satisfiability is `CNFSat`: a clause is a
list of pairs (variable, sign) and a formula is a list of clauses. A variable occurs in a clause
when the clause contains a literal on it, of either sign; these are the variables `CNFClause.vars`
of the clause. A clause that contains $x$, or $\neg x$, or both, or one of them several times,
counts once among the occurrences of $x$, and clauses at different positions of the formula count
separately. In the count of the distinct variables of a clause, $x$ also counts once, so a clause
with $x$ and $\neg x$ needs $k - 1$ further variables. The hypothesis $k \ge 1$ is needed: for
$k = 0$ the formula made of one empty clause meets the other two hypotheses and is unsatisfiable.

* `cnfSat_of_occurrences`: for $k \ge 1$, if every clause contains at least $k$ distinct variables
  and every variable occurs in at most $k$ clauses, the formula is satisfiable.

## References

* C. A. Tovey, *A simplified NP-complete satisfiability problem*, Discrete Applied Mathematics 8
  (1984).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.ToveyOccurrences

open Cslib.Logic.LegacyPL Finset

/-- **For $k \ge 1$, a CNF formula in which every clause contains at least $k$ distinct variables
and every variable occurs in at most $k$ clauses is satisfiable.** Let $\varphi$ be a CNF formula
and $k \ge 1$. Suppose that every clause of $\varphi$ contains literals on at least $k$ distinct
variables, and that for every variable $x$ at most $k$ positions of $\varphi$ hold a clause with a
literal on $x$, of either sign. Then some assignment satisfies every clause of $\varphi$.

Source: in substance, C. A. Tovey, *A simplified NP-complete satisfiability problem*, Discrete
Applied Mathematics 8 (1984); derived here: this statement. -/
theorem cnfSat_of_occurrences (φ : CNF) {k : ℕ} (hk : 1 ≤ k)
    (hvars : ∀ C ∈ φ, k ≤ C.vars.card) (hocc : ∀ x : ℕ, φ.countP (fun C => x ∈ C.vars) ≤ k) :
    CNFSat φ := by
  -- the variables of the clause in position `j`
  set t : Fin φ.length → Finset ℕ := fun j => (φ.get j).vars with ht
  have hcount : ∀ x : ℕ, #{j | x ∈ t j} ≤ k := by
    intro x
    have h := hocc x
    rw [← List.ofFn_get φ, List.countP_ofFn] at h
    simpa [ht] using h
  have hhall : ∀ s : Finset (Fin φ.length), #s ≤ #(s.biUnion t) := by
    intro s
    have h := card_mul_le_card_mul (r := fun j x => x ∈ t j) (s := s) (t := s.biUnion t)
      (m := k) (n := k)
      (fun j hi => by
        have hsub : (s.biUnion t).bipartiteAbove (fun j x => x ∈ t j) j = t j := by
          ext x
          simp only [bipartiteAbove, mem_filter, mem_biUnion]
          exact ⟨fun h => h.2, fun h => ⟨⟨j, hi, h⟩, h⟩⟩
        rw [hsub]
        simpa [ht] using hvars (φ.get j) (List.get_mem φ j))
      (fun x _ => (card_le_card fun j hi => by
        simp only [bipartiteBelow, mem_filter] at hi
        simp [hi.2]).trans (hcount x))
    exact Nat.le_of_mul_le_mul_right h hk
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hhall
  -- the clause in position `j` is satisfied through the variable `f j`
  refine ⟨fun x => decide (∃ j : Fin φ.length, f j = x ∧ (f j, true) ∈ φ.get j), ?_⟩
  intro C hC
  obtain ⟨j, rfl⟩ := List.get_of_mem hC
  obtain ⟨b, hmem⟩ := CNFClause.mem_vars.1 (hft j)
  by_cases htrue : (f j, true) ∈ φ.get j
  · exact ⟨f j, true, htrue, decide_eq_true ⟨j, rfl, htrue⟩⟩
  · have hb : b = false := by
      cases b
      · rfl
      · exact absurd hmem htrue
    subst hb
    refine ⟨f j, false, hmem, decide_eq_false ?_⟩
    rintro ⟨l, hl, hlt⟩
    rw [hf hl] at hlt
    exact htrue hlt

end Cslib.Algorithms.SAT.ToveyOccurrences
