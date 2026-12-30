/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Restriction
import CSLibExt.Algorithms.SAT.DavisPutnam.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Clauses touched by an autarky can be removed without changing satisfiability

When can clauses be set aside while solving a CNF formula? Take a set of literals with no
complementary pair that satisfies every clause containing one of its variables: an autarky. Then the
formula is satisfiable exactly when its clauses that contain no variable of the autarky are
satisfiable. A literal whose complement occurs in no clause gives an autarky by itself, hence the
pure literal rule: the clauses that contain such a literal can be removed. A minimally
unsatisfiable formula, unsatisfiable while every proper subset of its clauses is satisfiable, has no
autarky with a variable in one of its clauses.

**Setting.** The formulas and their satisfiability are `CNF` and `CNFSat`: a clause is a list of
pairs (variable, sign) and a formula is a list of clauses. The variables of a clause are
`CNFClause.vars`, and a set of literals is a finite set of pairs (variable, sign), whose variables
are the first components.

* `IsAutarky`: a set of literals without a complementary pair that satisfies every clause
  containing one of its variables.
* `cnfSat_iff`: removing the clauses that contain a variable of an autarky keeps satisfiability.
* `cnfSat_iff_pure`: if the complement of a literal occurs in no clause, removing the clauses that
  contain the literal keeps satisfiability.
* `disjoint_vars_of_isAutarky`: a minimally unsatisfiable formula has no autarky with a variable
  in one of its clauses.

## References

* B. Monien and E. Speckenmeyer, *Solving satisfiability in less than 2^n steps*, Discrete Applied
  Mathematics 10 (1985).
* M. Davis and H. Putnam, *A computing procedure for quantification theory*, Journal of the ACM 7
  (1960).
* O. Kullmann, *Investigations on autark assignments*, Discrete Applied Mathematics 107 (2000).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.Autarky

open Cslib.Logic.LegacyPL Finset

/-- **An autarky of a CNF formula: a set of literals without a complementary pair that satisfies
every clause containing one of its variables.** For a finite set $\alpha$ of literals $(x, b)$ and a
CNF formula $\varphi$: no variable $x$ has both $(x, \mathrm{true})$ and $(x, \mathrm{false})$ in
$\alpha$, and every clause of $\varphi$ that contains a variable of $\alpha$ contains a literal of
$\alpha$.

Source: B. Monien and E. Speckenmeyer, *Solving satisfiability in less than $2^n$ steps*,
Discrete Applied Mathematics 10 (1985); introduced here as notation. -/
def IsAutarky (α : Finset (ℕ × Bool)) (φ : CNF) : Prop :=
  (∀ x, ¬ ((x, true) ∈ α ∧ (x, false) ∈ α)) ∧
    ∀ C ∈ φ, ¬ Disjoint C.vars (α.image Prod.fst) → ∃ l ∈ C, l ∈ α

-- The assignment that follows the autarky on its variables and `v` elsewhere.
private def follow (α : Finset (ℕ × Bool)) (v : ℕ → Bool) (x : ℕ) : Bool :=
  if (x, true) ∈ α then true else if (x, false) ∈ α then false else v x

-- The assignment `follow α v` gives each literal of a consistent `α` its sign.
private theorem follow_mem {α : Finset (ℕ × Bool)} (hα : ∀ x, ¬ ((x, true) ∈ α ∧ (x, false) ∈ α))
    (v : ℕ → Bool) {x : ℕ} {b : Bool} (h : (x, b) ∈ α) : follow α v x = b := by
  cases b
  · have : (x, true) ∉ α := fun h' => hα x ⟨h', h⟩
    simp [follow, this, h]
  · simp [follow, h]

-- Outside the variables of `α`, `follow α v` agrees with `v`.
private theorem follow_not_mem {α : Finset (ℕ × Bool)} (v : ℕ → Bool) {x : ℕ}
    (h : x ∉ α.image Prod.fst) : follow α v x = v x := by
  have h1 : (x, true) ∉ α := fun h' => h (mem_image.2 ⟨_, h', rfl⟩)
  have h2 : (x, false) ∉ α := fun h' => h (mem_image.2 ⟨_, h', rfl⟩)
  simp [follow, h1, h2]

/-- **Removing the clauses that contain a variable of an autarky keeps satisfiability.** For an
autarky $\alpha$ of a CNF formula $\varphi$, $\varphi$ is satisfiable exactly when the clauses of
$\varphi$ that contain no variable of $\alpha$, kept in their order, form a satisfiable formula.

Source: in substance, B. Monien and E. Speckenmeyer, *Solving satisfiability in less than $2^n$
steps*, Discrete Applied Mathematics 10 (1985). Derived here: this statement. -/
theorem cnfSat_iff {α : Finset (ℕ × Bool)} {φ : CNF} (h : IsAutarky α φ) :
    CNFSat φ ↔ CNFSat (φ.filter fun C => Disjoint C.vars (α.image Prod.fst)) := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, fun C hC => hv C (List.mem_of_mem_filter hC)⟩
  · rintro ⟨v, hv⟩
    refine ⟨follow α v, fun C hC => ?_⟩
    by_cases hd : Disjoint C.vars (α.image Prod.fst)
    · obtain ⟨x, b, hxb, hvx⟩ := hv C (List.mem_filter.2 ⟨hC, by simpa using hd⟩)
      have hx : x ∉ α.image Prod.fst :=
        Finset.disjoint_left.1 hd (CNFClause.mem_vars.2 ⟨b, hxb⟩)
      exact ⟨x, b, hxb, by rw [follow_not_mem v hx, hvx]⟩
    · obtain ⟨⟨x, b⟩, hl, hlα⟩ := h.2 C hC hd
      exact ⟨x, b, hl, follow_mem h.1 v hlα⟩

/-- **If the complement of a literal occurs in no clause, removing the clauses that contain the
literal keeps satisfiability.** For a CNF formula $\varphi$ and a literal $(x, b)$ such that no
clause of $\varphi$ contains $(x, \lnot b)$, $\varphi$ is satisfiable exactly when the clauses of
$\varphi$ that do not contain $(x, b)$, kept in their order, form a satisfiable formula. If $(x, b)$
occurs in no clause either, nothing is removed.

Source: in substance, the pure literal rule of M. Davis and H. Putnam, *A computing procedure for
quantification theory*, Journal of the ACM 7 (1960). Derived here: this statement, as the case of
the elimination of a variable, which keeps satisfiability, in which no resolvent is formed. The
literal alone is also an autarky of the formula. -/
theorem cnfSat_iff_pure {φ : CNF} {x : ℕ} {b : Bool} (hneg : ∀ C ∈ φ, (x, !b) ∉ C) :
    CNFSat φ ↔ CNFSat (φ.filter fun C => (x, b) ∉ C) := by
  -- without the complement the elimination of `x` forms no resolvent, whatever the sign `b`
  have hmem : ∀ C, C ∈ CNF.eliminate x φ ↔ C ∈ φ.filter fun C => (x, b) ∉ C := by
    intro C
    rw [CNF.mem_eliminate, List.mem_filter, decide_eq_true_eq]
    cases b
    · constructor
      · rintro (⟨hC, -, h⟩ | ⟨D, hD, ⟨h, -⟩, -⟩)
        · exact ⟨hC, h⟩
        · exact absurd h (hneg D hD)
      · exact fun h => Or.inl ⟨h.1, hneg C h.1, h.2⟩
    · constructor
      · rintro (⟨hC, h, -⟩ | ⟨-, -, -, D, hD, ⟨h, -⟩, -⟩)
        · exact ⟨hC, h⟩
        · exact absurd h (hneg D hD)
      · exact fun h => Or.inl ⟨h.1, h.2, hneg C h.1⟩
  rw [← CNF.cnfSat_eliminate_iff x φ]
  simp only [CNFSat, hmem]

/-- **A minimally unsatisfiable formula has no autarky with a variable in one of its clauses.** For
a CNF formula $\varphi$ that no assignment satisfies, and such that for every set $S$ of positions
of $\varphi$ other than the set of all positions some assignment satisfies the clauses at the
positions of $S$, every autarky $\alpha$ of $\varphi$ has no variable in any clause of $\varphi$.

Source: in substance, O. Kullmann, *Investigations on autark assignments*, Discrete Applied
Mathematics 107 (2000). Derived here: this statement. -/
theorem disjoint_vars_of_isAutarky {φ : CNF} (hunsat : ¬ CNFSat φ)
    (hmin : ∀ S : Finset (Fin φ.length), S ≠ univ →
      ∃ v : ℕ → Bool, ∀ j ∈ S, ∃ x b, (x, b) ∈ φ.get j ∧ v x = b)
    {α : Finset (ℕ × Bool)} (h : IsAutarky α φ) :
    ∀ C ∈ φ, Disjoint C.vars (α.image Prod.fst) := by
  classical
  by_contra hne
  simp only [not_forall] at hne
  obtain ⟨C, hC, hd⟩ := hne
  obtain ⟨j₀, rfl⟩ := List.get_of_mem hC
  set S := univ.filter fun j : Fin φ.length => Disjoint (φ.get j).vars (α.image Prod.fst)
  have hS : S ≠ univ := fun hS => hd (by
    have := mem_univ j₀
    rw [← hS, mem_filter] at this
    exact this.2)
  obtain ⟨v, hv⟩ := hmin S hS
  refine hunsat ((cnfSat_iff h).2 ⟨v, fun D hD => ?_⟩)
  obtain ⟨hDφ, hDd⟩ := List.mem_filter.1 hD
  obtain ⟨j, rfl⟩ := List.get_of_mem hDφ
  exact hv j (mem_filter.2 ⟨mem_univ _, by simpa using hDd⟩)

end Cslib.Algorithms.SAT.Autarky
