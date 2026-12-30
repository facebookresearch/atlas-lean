/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Basic
public import CSLibExt.Logics.Propositional.CNF.Restriction
public import Mathlib.Order.Bounds.Defs
import CSLibExt.Algorithms.SAT.MaxSAT.Johnson
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Unsatisfiable CNF formulas with at least k distinct variables per clause have at least 2^k clauses

How few clauses can an unsatisfiable CNF formula have when each of its clauses has at least $k$
distinct variables? A clause with $k$ distinct variables is falsified by a fraction $2^{-k}$ of
the assignments, so fewer than $2^k$ such clauses leave an assignment that satisfies all of them;
this is the case of `assign_guarantee` in which every clause is satisfied. Conversely, the $2^k$
clauses that take every sign pattern on the variables $0, \dots, k - 1$ have exactly $k$ distinct
variables each and no common model. So the least number of clauses is $2^k$, whether the clauses
have exactly or at least $k$ distinct variables. For $k = 0$ it is $1$: the formula made of the
empty clause.

**Setting.** Formulas, satisfiability and the variables of a clause are `CNF`, `CNFSat` and
`CNFClause.vars`. A formula is a list of clauses, and a repeated clause counts each time in its
length, the number of clauses.

* `cnfSat_of_length_lt`: fewer than $2^k$ clauses, each with at least $k$ distinct variables, are
  satisfiable.
* `isLeast_length_eq`, `isLeast_length`: the least number of clauses of an unsatisfiable formula
  whose clauses have exactly, or at least, $k$ distinct variables is $2^k$.

## References

* D. S. Johnson, *Approximation algorithms for combinatorial problems*, Journal of Computer and
  System Sciences 9 (1974).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.FewClauses

open Cslib.Logic.LegacyPL Finset
open Cslib.Algorithms.SAT.MaxSAT Cslib.Algorithms.SAT.MaxSAT.Johnson

-- The literals over `Fin N` that occur in a clause.
private def toLits (N : ℕ) (C : CNFClause) : Finset (Lit N) :=
  univ.filter fun l : Lit N => ((l.1 : ℕ), l.2) ∈ C

-- A clause whose variables lie below `N` has at least as many literals over `Fin N` as variables.
private theorem card_vars_le (N : ℕ) {C : CNFClause} (hC : ∀ l ∈ C, l.1 < N) :
    C.vars.card ≤ (toLits N C).card := by
  classical
  refine le_trans (card_le_card fun x hx => ?_) (card_image_le (f := fun l : Lit N => l.1.val))
  obtain ⟨b, hb⟩ := CNFClause.mem_vars.1 hx
  exact mem_image.2 ⟨(⟨x, hC _ hb⟩, b), by simp [toLits, hb], rfl⟩

/-- **A CNF formula with fewer than $2^k$ clauses, each with at least $k$ distinct variables, is
satisfiable.** For a formula $\varphi$ whose clauses each have at least $k$ distinct variables and
whose number of clauses is less than $2^k$, some assignment satisfies every clause of $\varphi$.

Source: in substance, D. S. Johnson, *Approximation algorithms for combinatorial problems*,
Journal of Computer and System Sciences 9 (1974). Derived here: this statement, from the bound of
Johnson's algorithm. -/
theorem cnfSat_of_length_lt {φ : CNF} {k : ℕ} (hk : ∀ C ∈ φ, k ≤ C.vars.card)
    (hlen : φ.length < 2 ^ k) : CNFSat φ := by
  classical
  -- a bound on the variables
  set N := φ.vars.sup id + 1
  have hN : ∀ C ∈ φ, ∀ l ∈ C, l.1 < N := fun C hC l hl =>
    Nat.lt_succ_of_le (le_sup (f := id) (CNF.mem_vars.2 ⟨C, hC, l.2, hl⟩))
  set F : Formula N := φ.map (toLits N)
  have hF : ∀ C ∈ F, k ≤ C.card := by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hC
    exact (hk D hD).trans (card_vars_le N (hN D hD))
  have hg := assign_guarantee F k hF
  set x := assign F
  have hFlen : F.length = φ.length := List.length_map _
  -- Johnson's assignment satisfies every clause
  have hall : satCount F x = F.length := by
    have hle : satCount F x ≤ F.length := List.countP_le_length
    by_contra hne
    have hlt : (satCount F x : ℚ) + 1 ≤ F.length := by exact_mod_cast (by omega)
    have hlen' : (F.length : ℚ) + 1 ≤ 2 ^ k := by exact_mod_cast (by omega)
    have h2 : (2 : ℚ) ^ k * (1 / 2) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    have hpos : (0 : ℚ) < 2 ^ k := by positivity
    have h3 : 1 ≤ (1 / 2 : ℚ) ^ k * F.length := by linarith
    have h4 : (2 : ℚ) ^ k ≤ F.length := by
      calc (2 : ℚ) ^ k = 2 ^ k * 1 := (mul_one _).symm
        _ ≤ 2 ^ k * ((1 / 2) ^ k * F.length) := by gcongr
        _ = F.length := by rw [← mul_assoc, h2, one_mul]
    linarith
  have hsat : ∀ C ∈ F, satisfied C x = true := List.countP_eq_length.1 hall
  refine ⟨fun y => if h : y < N then x ⟨y, h⟩ else false, fun D hD => ?_⟩
  obtain ⟨l, hl, hxl⟩ := (satisfied_iff _ _).1 (hsat _ (List.mem_map_of_mem hD))
  refine ⟨l.1.val, l.2, (mem_filter.1 hl).2, ?_⟩
  simp [hxl]

/-- **The least number of clauses of an unsatisfiable CNF formula whose clauses each have exactly
$k$ distinct variables is $2^k$.** Some unsatisfiable formula of $2^k$ clauses has exactly $k$
distinct variables in each clause, and every unsatisfiable formula with exactly $k$ distinct
variables in each clause has at least $2^k$ clauses.

Source: in substance, D. S. Johnson, *Approximation algorithms for combinatorial problems*,
Journal of Computer and System Sciences 9 (1974). Derived here: this statement. -/
theorem isLeast_length_eq (k : ℕ) :
    IsLeast {m | ∃ φ : CNF, φ.length = m ∧ (∀ C ∈ φ, C.vars.card = k) ∧ ¬ CNFSat φ} (2 ^ k) := by
  classical
  refine ⟨⟨(univ : Finset (Fin k → Bool)).toList.map
      (fun s => (List.finRange k).map fun j => (j.val, s j)), ?_, ?_, ?_⟩, ?_⟩
  · simp
  · intro C hC
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hC
    have : CNFClause.vars ((List.finRange k).map fun j => (j.val, s j)) =
        (univ : Finset (Fin k)).map Fin.valEmbedding := by
      ext x
      simp only [CNFClause.mem_vars, List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq,
        mem_map, mem_univ, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨b, j, rfl, -⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨s j, j, rfl, rfl⟩
    rw [this, card_map, card_univ, Fintype.card_fin]
  · rintro ⟨v, hv⟩
    obtain ⟨x, b, hxb, hvx⟩ := hv _ (List.mem_map.2 ⟨fun j => !v j.val, mem_toList.2 (mem_univ _),
      rfl⟩)
    obtain ⟨j, -, hj⟩ := List.mem_map.1 hxb
    simp only [Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    simp at hvx
  · rintro m ⟨φ, rfl, hk, hφ⟩
    by_contra h
    exact hφ (cnfSat_of_length_lt (fun C hC => (hk C hC).ge) (by omega))

/-- **The least number of clauses of an unsatisfiable CNF formula whose clauses each have at least
$k$ distinct variables is $2^k$.** Some unsatisfiable formula of $2^k$ clauses has at least $k$
distinct variables in each clause, and every unsatisfiable formula with at least $k$ distinct
variables in each clause has at least $2^k$ clauses.

Source: in substance, D. S. Johnson, *Approximation algorithms for combinatorial problems*,
Journal of Computer and System Sciences 9 (1974). Derived here: this statement. -/
theorem isLeast_length (k : ℕ) :
    IsLeast {m | ∃ φ : CNF, φ.length = m ∧ (∀ C ∈ φ, k ≤ C.vars.card) ∧ ¬ CNFSat φ} (2 ^ k) := by
  obtain ⟨φ, hlen, hk, hφ⟩ := (isLeast_length_eq k).1
  refine ⟨⟨φ, hlen, fun C hC => (hk C hC).ge, hφ⟩, ?_⟩
  rintro m ⟨ψ, rfl, hk', hψ⟩
  by_contra h
  exact hψ (cnfSat_of_length_lt hk' (by omega))

end Cslib.Algorithms.SAT.FewClauses
