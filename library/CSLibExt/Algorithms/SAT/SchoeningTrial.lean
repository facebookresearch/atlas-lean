/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Semantics
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Schöning’s random-walk trial

This module models a single trial on the existing list-based CNF. For a formula on `n`
variables, the initial assignment is uniform on `Fin n → Bool`, equivalently `n` independent
fair bits. At each unsuccessful check with fuel left, the trial takes the first false clause in
list order and samples a literal **occurrence** uniformly. It flips only the selected variable.
An empty selected clause cannot supply a literal and causes failure.

## Reference

- Uwe Schöning, *A Probabilistic Algorithm for k-SAT and Constraint Satisfaction Problems*,
  FOCS 1999, [Section 2](https://www.cs.ubc.ca/~hutter/previous-earg/EmpAlgReadingGroup/schoening99randomized.pdf).
  The pseudocode permits any false clause and checks before each of its `3n` iterations.
  Here the first false clause is used, and the assignment is checked also after the last
  allowed flip, including the initial check when `n = 0`.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF.Schoening

/-- Extend an assignment on `Fin n` to the input type of the CNF semantics, taking all values
outside `Fin n` to be false. -/
def extendAssignment {n : ℕ} (a : Fin n → Bool) (x : ℕ) : Bool :=
  if hx : x < n then a ⟨x, hx⟩ else false

/-- The first clause in list order that the assignment falsifies, or `none` when all clauses
are satisfied. An empty clause, if selected, is returned as `some []`. -/
def firstFalseClause (φ : CNF) (a : ℕ → Bool) : Option CNFClause :=
  φ.find? fun c ↦ !(c.any fun l ↦ a l.1 == l.2)

/-- A scan finds no false clause exactly when the assignment satisfies the formula. -/
theorem firstFalseClause_eq_none_iff {φ : CNF} {a : ℕ → Bool} :
    firstFalseClause φ a = none ↔ φ.Satisfies a := by
  simp only [firstFalseClause, List.find?_eq_none, Bool.not_eq_true, Bool.not_eq_false',
    List.any_eq_true, beq_iff_eq, CNF.satisfies_def, CNFClause.satisfies_def]

/-- Run the walk from an explicit assignment with at most `fuel` flips. Check the current
assignment even at zero fuel, returning `some a` if it satisfies `φ`. Otherwise return `none`
if fuel is exhausted or the first false clause is empty. In the remaining case, draw a fresh
uniform index in that clause's list of literals (including repeated occurrences), flip its
variable, and recurse with one less unit of fuel. -/
noncomputable def walk {n : ℕ} (φ : CNF) (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (fuel : ℕ) (a : Fin n → Bool) : PMF (Option (Fin n → Bool)) :=
  match h : firstFalseClause φ (extendAssignment a) with
  | none => PMF.pure (some a)
  | some [] => PMF.pure none
  | some (l :: ls) =>
      match fuel with
      | 0 => PMF.pure none
      | fuel + 1 =>
          (PMF.uniformFintype (Fin (ls.length + 1))).bind fun i ↦
            let lit := (l :: ls).get i
            have hl : lit ∈ l :: ls := List.get_mem _ _
            let x : Fin n := ⟨lit.1, hφ _ (List.mem_of_find?_eq_some h) _ hl⟩
            walk φ hφ fuel (fun j ↦ if j = x then !(a j) else a j)
termination_by structural fuel

/-- **Schöning’s random-walk trial.** Given a CNF `φ` whose variable indices are below `n`,
draw a uniform Boolean assignment on `Fin n` and run the walk for at most `3 * n` flips,
returning a satisfying assignment on success or `none` on failure. The transition needs no
clause-width bound, so it applies in particular when each clause has at most `k` literals.
The initial assignment and the assignment after the last allowed flip are both checked. -/
noncomputable def trial {n : ℕ} (φ : CNF) (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) :
    PMF (Option (Fin n → Bool)) :=
  (PMF.uniformFintype (Fin n → Bool)).bind (walk φ hφ (3 * n))

/-- Every successful outcome in the support of the walk satisfies the input formula. -/
theorem satisfies_of_mem_walk_support {n : ℕ} {φ : CNF}
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {fuel : ℕ} {a b : Fin n → Bool}
    (hb : some b ∈ (walk φ hφ fuel a).support) : φ.Satisfies (extendAssignment b) := by
  induction fuel generalizing a with
  | zero =>
      rw [walk] at hb
      split at hb
      · rename_i h
        simp only [PMF.mem_support_pure_iff, Option.some.injEq] at hb
        simpa only [hb] using firstFalseClause_eq_none_iff.mp h
      · simp at hb
      · simp at hb
  | succ fuel ih =>
      rw [walk] at hb
      split at hb
      · rename_i h
        simp only [PMF.mem_support_pure_iff, Option.some.injEq] at hb
        simpa only [hb] using firstFalseClause_eq_none_iff.mp h
      · simp at hb
      · obtain ⟨i, _, hi⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
        exact ih hi

/-- A successful Schöning trial returns an assignment that satisfies the CNF. -/
theorem satisfies_of_mem_trial_support {n : ℕ} {φ : CNF}
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {a : Fin n → Bool}
    (ha : some a ∈ (trial φ hφ).support) : φ.Satisfies (extendAssignment a) := by
  obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp ha
  exact satisfies_of_mem_walk_support hφ hb

/-- A CNF admitting a successful outcome of the trial is satisfiable in the existing CNF
semantics. -/
theorem cnfSat_of_mem_trial_support {n : ℕ} {φ : CNF}
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n) {a : Fin n → Bool}
    (ha : some a ∈ (trial φ hφ).support) : CNFSat φ :=
  cnfSat_iff_exists_satisfies.mpr ⟨extendAssignment a, satisfies_of_mem_trial_support hφ ha⟩

/-- **A Schöning trial over no variables succeeds surely.** Let $\varphi$ be a CNF formula, a
finite list of clauses, each a finite list of literals $(x, b)$ with a variable index
$x \in \mathbb{N}$ and a polarity $b \in \{\mathrm{true}, \mathrm{false}\}$. Assume that every
variable index occurring in $\varphi$ is less than $0$, that is, no literal occurs in $\varphi$,
and that $\varphi$ is satisfiable: some assignment
$v : \mathbb{N} \to \{\mathrm{true}, \mathrm{false}\}$ gives every clause of $\varphi$ a literal
$(x, b)$ with $v(x) = b$. One Schöning trial on $\varphi$ over $n = 0$ variables takes the only
assignment of no variables and allows no flip: it returns that assignment if it satisfies
$\varphi$, and no assignment otherwise. Then the trial returns an assignment with probability
one.

Source: derived here. -/
theorem trial_success_eq_one_of_zero {φ : CNF} (hsat : CNFSat φ)
    (hφ : ∀ c ∈ φ, ∀ l ∈ c, l.1 < 0) :
    (trial φ hφ).toOuterMeasure {o | o.isSome} = 1 := by
  obtain rfl : φ = [] := by
    obtain ⟨v, hv⟩ := hsat
    cases φ with
    | nil => rfl
    | cons c φ =>
        obtain ⟨x, b, hxb, -⟩ := hv c List.mem_cons_self
        exact absurd (hφ c List.mem_cons_self _ hxb) (Nat.not_lt_zero _)
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro o ho
  obtain ⟨a, -, ha⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  have hwalk : walk [] hφ (3 * 0) a = PMF.pure (some a) := by
    rw [walk.eq_def]
    rfl
  rw [hwalk, PMF.mem_support_pure_iff] at ha
  simp [ha]

end Cslib.Logic.LegacyPL.CNF.Schoening
