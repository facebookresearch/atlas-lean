/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RenamableHornSubformulaDefs
public import CSLibExt.Algorithms.SAT.TwoSAT.Basic

/-!
# When switching some variables can make a CNF formula Horn

Horn formulas, whose clauses have at most one positive literal, are solved by unit propagation.
When does switching the signs of some variables turn a CNF formula into a Horn formula? Switching
the variables of a set $S$ makes a literal $(x, b)$ positive exactly when $x \in S$ and $b$ is
negative, or $x \notin S$ and $b$ is positive. So a clause keeps at most one positive literal
exactly when, for every two distinct literals $\ell, m$ of the clause, $S$ read as an assignment
satisfies $\ell \vee m$. The switchings that make the formula Horn are therefore the models of the
2-CNF formula of its literal pairs, and by the criterion for 2-CNF formulas some switching exists
exactly when no variable $x$ has implication paths from $x$ to $\lnot x$ and back.

**Setting.** Formulas, satisfiability, Horn formulas and switchings are `CNF`, `CNFSat`, `IsHorn`
and `switch`; `IsHorn` counts distinct positive literals, so two copies of a literal give no pair
with each other, while each copy pairs with every different literal of its clause. The implication
paths are `ImpReach` of the criterion `cnfSat_iff_of_isTwoCNF`.

* `pairs`: the 2-CNF formula of the literal pairs of a formula.
* `isHorn_switch_iff`: a switching makes the formula Horn exactly when it satisfies the pairs.
* `exists_isHorn_switch_iff`: some switching makes the formula Horn exactly when the pairs are
  satisfiable.
* `isTwoCNF_pairs`: the pairs form a 2-CNF formula.
* `exists_isHorn_switch_iff_impReach`: some switching makes the formula Horn exactly when no
  variable has implication paths from $x$ to $\lnot x$ and back in the pairs.

## References

* H. R. Lewis, *Renaming a set of clauses as a Horn set*, Journal of the ACM 25 (1978).
-/

@[expose] public section

namespace Cslib.Algorithms.SAT.Horn.Renaming

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.Horn Cslib.Algorithms.SAT.TwoSAT
open MetaMathlibExt.Complexity.NPComplete.RenamableHornSubformula

/-- **The 2-CNF formula of the literal pairs of a CNF formula.** For a CNF formula $\varphi$, the
formula with one clause $\ell \vee m$ for every clause $C$ of $\varphi$ and every two literals
$\ell \ne m$ of $C$, in both orders and once for each occurrence. Two copies of a literal give no
clause with each other, and a clause with $x$ and $\lnot x$ gives the clauses $x \vee \lnot x$ and
$\lnot x \vee x$.

Source: in substance, H. R. Lewis, *Renaming a set of clauses as a Horn set*, Journal of the ACM
25 (1978); introduced here as notation. -/
def pairs (φ : CNF) : CNF :=
  φ.flatMap fun C => C.flatMap fun l => (C.filter (· ≠ l)).map fun m => [l, m]

-- Membership in the 2-CNF of literal pairs.
private theorem mem_pairs {φ : CNF} {D : CNFClause} :
    D ∈ pairs φ ↔ ∃ C ∈ φ, ∃ l ∈ C, ∃ m ∈ C, m ≠ l ∧ D = [l, m] := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, ne_eq, decide_not,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨C, hC, l, hl, m, ⟨hm, hml⟩, rfl⟩
    exact ⟨C, hC, l, hl, m, hm, hml, rfl⟩
  · rintro ⟨C, hC, l, hl, m, hm, hml, rfl⟩
    exact ⟨C, hC, l, hl, m, ⟨hm, hml⟩, rfl⟩

/-- **Switching the variables of $S$ makes a CNF formula Horn exactly when $S$, read as an
assignment, satisfies the 2-CNF formula of its literal pairs.** For a CNF formula $\varphi$ and a
set of variables given by $S : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$, the switched
formula has at most one distinct positive literal in each clause if and only if every clause of the
literal pairs contains a literal $(x, b)$ with $S(x) = b$.

Source: in substance, H. R. Lewis, *Renaming a set of clauses as a Horn set*, Journal of the ACM
25 (1978). Derived here: this statement. -/
theorem isHorn_switch_iff (φ : CNF) (S : ℕ → Bool) :
    IsHorn (switch S φ) ↔ ∀ D ∈ pairs φ, ∃ x b, (x, b) ∈ D ∧ S x = b := by
  simp only [IsHorn, switch, List.mem_map]
  constructor
  · intro h D hD
    obtain ⟨C, hC, ⟨x, b⟩, hl, ⟨y, c⟩, hm, hml, rfl⟩ := mem_pairs.1 hD
    by_contra hno
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_exists,
      not_and] at hno
    have hx : S x = !b := by
      cases hb : S x <;> cases b <;> simp_all
    have hy : S y = !c := by
      cases hc : S y <;> cases c <;> simp_all
    have := h _ ⟨C, hC, rfl⟩ _ (List.mem_map.2 ⟨_, hl, rfl⟩) _ (List.mem_map.2 ⟨_, hm, rfl⟩)
      (by simp [hx]) (by simp [hy])
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, hbc⟩ := this
    have : b = c := by
      rw [hx] at hy
      cases b <;> cases c <;> simp_all
    exact hml (by rw [this])
  · rintro h C' ⟨C, hC, rfl⟩ l' hl' m' hm' hl2 hm2
    obtain ⟨⟨x, b⟩, hl, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨⟨y, c⟩, hm, rfl⟩ := List.mem_map.1 hm'
    by_cases hml : (y, c) = (x, b)
    · rw [hml]
    · obtain ⟨z, d, hzd, hS⟩ := h [(x, b), (y, c)] (mem_pairs.2 ⟨C, hC, _, hl, _, hm, hml, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hzd
      exfalso
      rcases hzd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hS] at hl2
      · simp [hS] at hm2

/-- **Some switching of variables makes a CNF formula Horn exactly when the 2-CNF formula of its
literal pairs is satisfiable.** For a CNF formula $\varphi$, some set of variables switches
$\varphi$ into a Horn formula if and only if the literal pairs of $\varphi$ are satisfiable; the
switchings are its models.

Source: in substance, H. R. Lewis, *Renaming a set of clauses as a Horn set*, Journal of the ACM
25 (1978). Derived here: this statement. -/
theorem exists_isHorn_switch_iff (φ : CNF) :
    (∃ S, IsHorn (switch S φ)) ↔ CNFSat (pairs φ) :=
  exists_congr fun S => isHorn_switch_iff φ S

/-- **The literal pairs of a CNF formula form a 2-CNF formula.** Every clause of the literal pairs
has exactly two literals.

Source: derived here. -/
theorem isTwoCNF_pairs (φ : CNF) : IsTwoCNF (pairs φ) := by
  intro D hD
  obtain ⟨C, -, l, -, m, -, -, rfl⟩ := mem_pairs.1 hD
  simp

/-- **Some switching of variables makes a CNF formula Horn exactly when, through the implication
graph of the 2-CNF formula of its literal pairs, no variable $x$ has paths from $x$ to $\lnot x$ and
from $\lnot x$ to $x$.** For a CNF formula $\varphi$, some set of variables switches $\varphi$ into
a Horn formula if and only if, for every variable $x$, the implication graph of the literal pairs of
$\varphi$ does not have both a path from $(x, \mathrm{true})$ to $(x, \mathrm{false})$ and a path
back.

Source: in substance, H. R. Lewis, *Renaming a set of clauses as a Horn set*, Journal of the ACM
25 (1978), with the criterion for 2-CNF formulas. Derived here: this statement. -/
theorem exists_isHorn_switch_iff_impReach (φ : CNF) :
    (∃ S, IsHorn (switch S φ)) ↔
      ∀ x, ¬ (ImpReach (pairs φ) (x, true) (x, false) ∧
        ImpReach (pairs φ) (x, false) (x, true)) := by
  rw [exists_isHorn_switch_iff, cnfSat_iff_of_isTwoCNF (isTwoCNF_pairs φ)]
  refine ⟨fun h => h.2, fun h => ⟨fun hD => ?_, h⟩⟩
  obtain ⟨C, -, l, -, m, -, -, h⟩ := mem_pairs.1 hD
  simp at h

end Cslib.Algorithms.SAT.Horn.Renaming
