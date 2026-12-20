/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# School-choice lotteries and ex ante stability

In a school-choice problem, students with strict preferences over schools are matched to schools
with quotas, which rank the students by weak priorities. A random matching gives each student a
probability of each school, and a lottery over matchings induces one. Kesten and Ünver call a
random matching ex ante stable when no student has a positive probability of a school it likes
less than a school `c` while a student of strictly lower priority at `c` has a positive
probability of `c`. Strong ex ante stability also requires that, at each school, a student who risks
a worse school has at least as high a chance there as every student of equal priority there.

## Main definitions

* `Problem`: a school-choice problem, with the quotas, the students' strict preferences and the
  schools' weak priorities.
* `IsRandomMatching`, `IsMatching`, `IsLottery`, `induced`: random matchings, matchings, lotteries
  over matchings and the random matching a lottery induces.
* `IsStable`, `IsExPostStable`: stable matchings, and random matchings induced by a lottery over
  stable matchings.
* `HasExAnteJustifiedEnvy`, `IsExAnteStable`, `HasExAnteDiscrimination`,
  `IsStronglyExAnteStable`: ex ante justified envy and stability, and ex ante discrimination and
  strong ex ante stability.

## Main results

* `isStable_of_isExAnteStable_induced`: every matching in the support of a lottery that induces an
  ex ante stable random matching is stable.

## Implementation notes

A matching is a map `μ` from students to schools that fills every school's quota, and
`matchingMatrix μ` is its matrix of zeros and ones; the random matchings with entries zero or one
are exactly these matrices (`isRandomMatching_matchingMatrix_iff` and
`exists_isMatching_of_isRandomMatching`). A lottery is a nonnegative weight on the maps from
students to schools, summing to one and vanishing off the matchings. `induced`, stability, ex post
stability and the ex ante notions are defined for any weights, assignment or real matrix, as the
theorem applies them to the matrix of arbitrary nonnegative weights. The strict part `i ≻_c j` and
the indifference part `i ∼_c j` of a weak priority are `Problem.HigherPriority` and
`Problem.EqualPriority`.

Public helpers: `Problem.HigherPriority`, `Problem.EqualPriority`,
`Problem.not_higherPriority_self`, `matchingMatrix`, `isRandomMatching_matchingMatrix_iff`,
`exists_isMatching_of_isRandomMatching`, `isRandomMatching_induced` and
`isExAnteStable_matchingMatrix_iff`, the last stating that for a matching, ex ante stability is
stability.

## References

* O. Kesten and M. U. Ünver, *A theory of school-choice lotteries*, Theoretical Economics 10
  (2015), 543–595.
-/

@[expose] public section

open Finset MathlibExt.Order

namespace MathlibExt.GameTheory.Matching.SchoolChoiceLotteries

/-- **School-choice problem.** A school-choice problem has a finite set $I$ of students, a finite
set $C$ of schools with quotas $q_c$, positive integers with $\sum_{c\in C}q_c=|I|$, a strict
preference $P_i$ of each student $i$ over the schools, a strict total order under which every school
is acceptable, and a weak priority order $\succsim_c$ of each school $c$ over the students, a
complete and transitive (so reflexive) relation, where $i\succsim_c j$ means that $i$ has at least
as high priority as $j$ at $c$.

Source: O. Kesten and M. U. Ünver, "A theory of school-choice lotteries", *Theoretical Economics*
10 (2015), 543–595, Section 3. -/
structure Problem (I C : Type*) [Fintype I] [Fintype C] where
  /-- The quota of each school. -/
  quota : C → ℕ
  quota_pos : ∀ c, 0 < quota c
  sum_quota : ∑ c, quota c = Fintype.card I
  /-- The strict preference of each student over the schools: `(pref i).lt a b` means that `i`
  prefers `a` to `b`. -/
  pref : I → StrictTotalOrder C
  /-- The weak priority order of each school: `priority c i j` when `i` has at least as high
  priority as `j` at `c`. -/
  priority : C → I → I → Prop
  priority_total : ∀ c i j, priority c i j ∨ priority c j i
  priority_trans : ∀ c i j k, priority c i j → priority c j k → priority c i k

namespace Problem

variable {I C : Type*} [Fintype I] [Fintype C] (P : Problem I C)

-- Strict priority: `i ≻_c j`, that is, `i ≿_c j` but not `j ≿_c i`.
def HigherPriority (c : C) (i j : I) : Prop := P.priority c i j ∧ ¬ P.priority c j i

-- Equal priority: `i ∼_c j`, that is, `i ≿_c j` and `j ≿_c i`.
def EqualPriority (c : C) (i j : I) : Prop := P.priority c i j ∧ P.priority c j i

-- Strict priority is irreflexive.
theorem not_higherPriority_self (c : C) (i : I) : ¬ P.HigherPriority c i i :=
  fun h => h.2 h.1

end Problem

variable {I C : Type*} [Fintype I] [Fintype C]

/-- **Random matching.** In a school-choice problem with students $I$, schools $C$ and quotas $q_c$,
a random matching is a real matrix $\rho=[\rho_{i,c}]$ with $0\le\rho_{i,c}\le 1$ for every student
$i$ and school $c$, $\sum_{c\in C}\rho_{i,c}=1$ for every student and $\sum_{i\in I}\rho_{i,c}=q_c$
for every school; $\rho_{i,c}$ is the probability that $i$ is matched to $c$.

Source: O. Kesten and M. U. Ünver, "A theory of school-choice lotteries", *Theoretical Economics*
10 (2015), 543–595, Section 3. -/
def IsRandomMatching (P : Problem I C) (ρ : I → C → ℝ) : Prop :=
  (∀ i c, 0 ≤ ρ i c ∧ ρ i c ≤ 1) ∧ (∀ i, ∑ c, ρ i c = 1) ∧ ∀ c, ∑ i, ρ i c = P.quota c

/-- **Matching.** In a school-choice problem with quotas $q_c$, a (deterministic) matching is an
assignment $\mu$ of a school $\mu_i$ to each student $i$ such that each school $c$ is assigned to
exactly $q_c$ students.

Source: introduced here, for the matchings of O. Kesten and M. U. Ünver, "A theory of school-choice
lotteries", *Theoretical Economics* 10 (2015), 543–595, Section 3, which are defined there as the
random matchings with entries $0$ and $1$, $\mu_i$ denoting the school of student $i$. -/
def IsMatching [DecidableEq C] (P : Problem I C) (μ : I → C) : Prop :=
  ∀ c, #{i | μ i = c} = P.quota c

omit [Fintype I] [Fintype C] in
-- The matrix of an assignment of schools to students: `1` at `(i, μ i)` and `0` elsewhere.
def matchingMatrix [DecidableEq C] (μ : I → C) (i : I) (c : C) : ℝ := if μ i = c then 1 else 0

/-- **Lottery over matchings.** In a school-choice problem, a lottery is a probability distribution
$\lambda$ over the matchings: a weight $\lambda_\mu\ge 0$ on each assignment $\mu$ of schools to
students, zero unless $\mu$ is a matching, with $\sum_\mu\lambda_\mu=1$. Its support is the set of
the matchings $\mu$ with $\lambda_\mu>0$.

Source: O. Kesten and M. U. Ünver, "A theory of school-choice lotteries", *Theoretical Economics*
10 (2015), 543–595, Section 3. -/
def IsLottery [DecidableEq I] [DecidableEq C] (P : Problem I C) (lam : (I → C) → ℝ) : Prop :=
  (∀ μ, 0 ≤ lam μ) ∧ (∀ μ, lam μ ≠ 0 → IsMatching P μ) ∧ ∑ μ, lam μ = 1

/-- **Matrix induced by weights on assignments.** Given finite student and school sets and a real
weight $\lambda_\mu$ on each assignment $\mu$ of schools to students, $\rho^\lambda$ is the matrix
with $\rho^\lambda_{i,c}=\sum_{\mu:\,\mu_i=c}\lambda_\mu$, the total weight of the assignments that
send student $i$ to school $c$; when $\lambda$ is a lottery over matchings, $\lambda$ induces
$\rho^\lambda$, and $\rho^\lambda_{i,c}$ is the probability that $i$ is matched to $c$.

Source: introduced here, for the random matching induced by a lottery of O. Kesten and M. U. Ünver,
"A theory of school-choice lotteries", *Theoretical Economics* 10 (2015), 543–595, Section 3,
which is defined there for lotteries over matchings. -/
def induced [DecidableEq I] [DecidableEq C] (lam : (I → C) → ℝ) (i : I) (c : C) : ℝ :=
  ∑ μ ∈ univ.filter (fun μ : I → C => μ i = c), lam μ

/-- **Stable matching.** In a school-choice problem, an assignment $\mu$ of schools to students, a
matching or not, is stable if there are no students $i$ and $j$ such that $i$ prefers $\mu_j$ to
$\mu_i$ and $i$ has strictly higher priority than $j$ at $\mu_j$.

Source: introduced here, for the stable matchings of O. Kesten and M. U. Ünver, "A theory of
school-choice lotteries", *Theoretical Economics* 10 (2015), 543–595, Section 4.1, which are
defined there for matchings. -/
def IsStable (P : Problem I C) (μ : I → C) : Prop :=
  ∀ i j, (P.pref i).lt (μ j) (μ i) → ¬ P.HigherPriority (μ j) i j

/-- **Ex post stability.** In a school-choice problem, a real matrix $\rho=[\rho_{i,c}]$, one row
for each student and one column for each school, is ex post stable if some lottery whose support
consists of stable matchings induces it.

Source: introduced here, for the ex post stable random matchings of O. Kesten and M. U. Ünver, "A
theory of school-choice lotteries", *Theoretical Economics* 10 (2015), 543–595, Section 4.1, which
are defined there for random matchings. -/
def IsExPostStable [DecidableEq I] [DecidableEq C] (P : Problem I C) (ρ : I → C → ℝ) :
    Prop :=
  ∃ lam, IsLottery P lam ∧ (∀ μ, 0 < lam μ → IsStable P μ) ∧ induced lam = ρ

/-- **Ex ante justified envy.** In a school-choice problem, a real matrix $\rho=[\rho_{i,c}]$, one
row for each student and one column for each school, a random matching or not, causes ex ante
justified envy of a student $i$ toward a student $j\ne i$ at a school $c$ if $i$ has strictly higher
priority than $j$ at $c$, $\rho_{j,c}>0$, and $\rho_{i,a}>0$ for some school $a$ that $i$ likes less
than $c$.

Source: introduced here, for the ex ante justified envy of O. Kesten and M. U. Ünver, "A theory of
school-choice lotteries", *Theoretical Economics* 10 (2015), 543–595, Section 4.2, which is
defined there for random matchings. -/
def HasExAnteJustifiedEnvy (P : Problem I C) (ρ : I → C → ℝ) (i j : I) (c : C) : Prop :=
  j ≠ i ∧ P.HigherPriority c i j ∧ 0 < ρ j c ∧ ∃ a, (P.pref i).lt c a ∧ 0 < ρ i a

/-- **Ex ante stability.** In a school-choice problem, a real matrix $\rho=[\rho_{i,c}]$, one row
for each student and one column for each school, a random matching or not, is ex ante stable if it
causes no ex ante justified envy: there are no students $i\ne j$ and schools $c$ and $a$ such that
$i$ has strictly higher priority than $j$ at $c$, $\rho_{j,c}>0$, $i$ prefers $c$ to $a$ and
$\rho_{i,a}>0$.

Source: introduced here, for the ex ante stable random matchings of O. Kesten and M. U. Ünver, "A
theory of school-choice lotteries", *Theoretical Economics* 10 (2015), 543–595, Section 4.2, which
are defined there for random matchings. -/
def IsExAnteStable (P : Problem I C) (ρ : I → C → ℝ) : Prop :=
  ∀ i j c, ¬ HasExAnteJustifiedEnvy P ρ i j c

/-- **Ex ante discrimination.** In a school-choice problem, a real matrix $\rho=[\rho_{i,c}]$, one
row for each student and one column for each school, a random matching or not, induces ex ante
discrimination between students $i$ and $j$ at a school $c$ if $i$ and $j$ have equal priority at
$c$, $\rho_{i,c}<\rho_{j,c}$, and $\rho_{i,a}>0$ for some school $a$ that $i$ likes less than $c$.

Source: introduced here, for the ex ante discrimination of O. Kesten and M. U. Ünver, "A theory of
school-choice lotteries", *Theoretical Economics* 10 (2015), 543–595, Section 4.2, which is
defined there for random matchings. -/
def HasExAnteDiscrimination (P : Problem I C) (ρ : I → C → ℝ) (i j : I) (c : C) : Prop :=
  P.EqualPriority c i j ∧ ρ i c < ρ j c ∧ ∃ a, (P.pref i).lt c a ∧ 0 < ρ i a

/-- **Strong ex ante stability.** In a school-choice problem, a real matrix $\rho=[\rho_{i,c}]$, one
row for each student and one column for each school, a random matching or not, is strongly ex ante
stable if it is ex ante stable and induces no ex ante discrimination: there are no students $i$
and $j$ of equal priority at a school $c$ with $\rho_{i,c}<\rho_{j,c}$ and $\rho_{i,a}>0$ for some
school $a$ that $i$ likes less than $c$.

Source: introduced here, for the strongly ex ante stable random matchings of O. Kesten and
M. U. Ünver, "A theory of school-choice lotteries", *Theoretical Economics* 10 (2015), 543–595,
Section 4.2, which are defined there for random matchings. -/
def IsStronglyExAnteStable (P : Problem I C) (ρ : I → C → ℝ) : Prop :=
  IsExAnteStable P ρ ∧ ∀ i j c, ¬ HasExAnteDiscrimination P ρ i j c

/-! #### Helpers -/

variable {P : Problem I C} [DecidableEq C]

omit [Fintype I] in
-- The row of the matrix of an assignment sums to one.
private theorem sum_matchingMatrix_row (μ : I → C) (i : I) : ∑ c, matchingMatrix μ i c = 1 := by
  simp [matchingMatrix]

omit [Fintype C] in
-- The column of the matrix of an assignment sums to the number of students assigned the school.
private theorem sum_matchingMatrix_col (μ : I → C) (c : C) :
    ∑ i, matchingMatrix μ i c = #{i | μ i = c} := by
  simp [matchingMatrix]

-- The matrix of an assignment is a random matching exactly when the assignment is a matching.
theorem isRandomMatching_matchingMatrix_iff (μ : I → C) :
    IsRandomMatching P (matchingMatrix μ) ↔ IsMatching P μ := by
  constructor
  · rintro ⟨-, -, hcol⟩ c
    have h := hcol c
    rw [sum_matchingMatrix_col] at h
    exact_mod_cast h
  · intro h
    refine ⟨fun i c => ?_, sum_matchingMatrix_row μ, fun c => ?_⟩
    · unfold matchingMatrix
      split_ifs <;> norm_num
    · rw [sum_matchingMatrix_col, h c]

-- A random matching whose entries are all zero or one is the matrix of a matching.
theorem exists_isMatching_of_isRandomMatching {ρ : I → C → ℝ} (h : IsRandomMatching P ρ)
    (h01 : ∀ i c, ρ i c = 0 ∨ ρ i c = 1) : ∃ μ, IsMatching P μ ∧ matchingMatrix μ = ρ := by
  -- Each row has an entry `1`, as the entries sum to one.
  have hex : ∀ i, ∃ c, ρ i c = 1 := by
    intro i
    by_contra hne
    push Not at hne
    have : ∑ c, ρ i c = 0 := Finset.sum_eq_zero fun c _ => (h01 i c).resolve_right (hne c)
    linarith [h.2.1 i]
  choose μ hμ using hex
  -- It is the only one, as the other entries are nonnegative.
  have hrow : ∀ i c, ρ i c = matchingMatrix μ i c := by
    intro i c
    unfold matchingMatrix
    split_ifs with hc
    · rw [← hc, hμ i]
    · rcases h01 i c with h0 | h1
      · exact h0
      · have hle : ρ i (μ i) + ρ i c ≤ ∑ d, ρ i d := by
          rw [← Finset.sum_pair hc]
          exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun d _ _ => (h.1 i d).1
        linarith [h.2.1 i, hμ i]
  have hmat : matchingMatrix μ = ρ := funext fun i => funext fun c => (hrow i c).symm
  refine ⟨μ, (isRandomMatching_matchingMatrix_iff μ).1 (hmat ▸ h), hmat⟩

section Lotteries

variable [DecidableEq I]

-- The random matching induced by a lottery is a random matching.
theorem isRandomMatching_induced {lam : (I → C) → ℝ} (h : IsLottery P lam) :
    IsRandomMatching P (induced lam) := by
  obtain ⟨hnonneg, hmatch, hsum⟩ := h
  refine ⟨fun i c => ⟨Finset.sum_nonneg fun μ _ => hnonneg μ, ?_⟩, fun i => ?_, fun c => ?_⟩
  · calc induced lam i c ≤ ∑ μ, lam μ :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun μ _ _ => hnonneg μ
      _ = 1 := hsum
  · unfold induced
    rw [Finset.sum_fiberwise univ (fun μ : I → C => μ i) lam, hsum]
  · -- Count, for each matching, the students it sends to `c`.
    have hcount : ∀ μ : I → C, (#{i | μ i = c} : ℝ) * lam μ = P.quota c * lam μ := by
      intro μ
      by_cases h0 : lam μ = 0
      · simp [h0]
      · rw [hmatch μ h0 c]
    calc ∑ i, induced lam i c = ∑ i, ∑ μ, if μ i = c then lam μ else 0 := by
          simp only [induced, Finset.sum_filter]
      _ = ∑ μ, ∑ i, if μ i = c then lam μ else 0 := Finset.sum_comm
      _ = ∑ μ, (#{i | μ i = c} : ℝ) * lam μ := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_boole, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
      _ = ∑ μ, (P.quota c : ℝ) * lam μ := Finset.sum_congr rfl fun μ _ => hcount μ
      _ = P.quota c := by rw [← Finset.mul_sum, hsum, mul_one]

-- A matching with positive weight contributes its entries to the induced matrix.
private theorem lt_induced {lam : (I → C) → ℝ} (hnonneg : ∀ μ, 0 ≤ lam μ) {μ : I → C}
    (hμ : 0 < lam μ) (i : I) : 0 < induced lam i (μ i) :=
  lt_of_lt_of_le hμ (Finset.single_le_sum (fun ν _ => hnonneg ν) (by simp))

/-! #### Results -/

/-- **Lotteries inducing an ex ante stable random matching are over stable matchings.** In a
school-choice problem, let $\lambda$ be a lottery over matchings, or more generally any nonnegative
weight $\lambda_\mu$ on the assignments $\mu$ of schools to students, and let $\rho$ be the matrix
it induces, $\rho_{i,c}=\sum_{\mu:\,\mu_i=c}\lambda_\mu$. If $\rho$ is ex ante stable, then every
assignment $\mu$ with positive weight is stable. When the weights form a lottery, these assignments
are precisely the matchings in its support.

Source's version: the source states this for a lottery inducing an ex ante stable random
matching; only the nonnegativity of the weights is used.

Source: O. Kesten and M. U. Ünver, "A theory of school-choice lotteries", *Theoretical Economics*
10 (2015), 543–595, Proposition 1 (second part) and its proof, Section 4.2. -/
theorem isStable_of_isExAnteStable_induced {lam : (I → C) → ℝ} {ρ : I → C → ℝ}
    (hnonneg : ∀ μ, 0 ≤ lam μ) (hρ : IsExAnteStable P ρ) (hind : induced lam = ρ) :
    ∀ μ, 0 < lam μ → IsStable P μ := by
  intro μ hμ i j hpref hhigh
  subst hind
  have hne : j ≠ i := by
    rintro rfl
    exact P.not_higherPriority_self _ _ hhigh
  exact hρ i j (μ j) ⟨hne, hhigh, lt_induced hnonneg hμ j, μ i, hpref, lt_induced hnonneg hμ i⟩

end Lotteries

-- For a matching, ex ante stability is stability: the matrix of an assignment `μ` of schools to
-- students is ex ante stable if and only if `μ` is stable (Kesten and Ünver 2015, Section 4.2).
theorem isExAnteStable_matchingMatrix_iff (μ : I → C) :
    IsExAnteStable P (matchingMatrix μ) ↔ IsStable P μ := by
  constructor
  · intro h i j hpref hhigh
    have hne : j ≠ i := by
      rintro rfl
      exact P.not_higherPriority_self _ _ hhigh
    exact h i j (μ j) ⟨hne, hhigh, by simp [matchingMatrix], μ i, hpref, by simp [matchingMatrix]⟩
  · rintro h i j c ⟨-, hhigh, hjc, a, hca, hia⟩
    have hj : μ j = c := by
      by_contra hc
      simp [matchingMatrix, hc] at hjc
    have hi : μ i = a := by
      by_contra ha
      simp [matchingMatrix, ha] at hia
    subst hj hi
    exact h i j hca hhigh

end MathlibExt.GameTheory.Matching.SchoolChoiceLotteries
