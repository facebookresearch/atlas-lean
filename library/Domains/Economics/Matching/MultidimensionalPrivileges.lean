/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.Contracts.Choice
public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# College admission with multidimensional privileges

Aygün and Bó's model of college admissions in which students may claim several overlapping
affirmative action privileges, and programs reserve seats for each combination of claimed
privileges, here for `k` privileges (`Problem`, `collegeAdmissionPredicates`): choice functions,
privilege monotonicity, fairness, legalistic and in-spirit affirmative action objectives, weakly
disadvantaged minorities, stability and incentive compatibility.

## Main results

* `collegeAdmissionPredicates`: the predicates of the model.
* `not_exists_fair_legalistic`: when weakly disadvantaged minorities fails, no choice function is
  both fair and legalistic.
* `multidimensionalPrivilegesChoice`: the multidimensional privileges choice function of a program.
* `multidimensionalPrivilegesChoice_privilegeMonotonic_fair`: it is privilege monotonic, and its
  chosen set is fair on menus with at most one contract per student.

## Implementation notes

* Privilege vectors are `Fin k → Bool`, compared componentwise; the source's model has `k = 3`
  privileges (public high school, minority and low income), and its Section VI.A has `k`.
* A program's choice function is a `ChoiceFn` of contracts, with the model's conditions in
  `IsChoiceFunction`.
* The multidimensional privileges choice function fills the seats in their order of precedence
  (`fillSeats`). Each seat takes the available contract that maximizes its rank `seatKey`, a triple
  compared lexicographically: the class (`2 ^ k` for the contracts whose vector is at least the
  seat's, the binary value of the vector otherwise), the grade, and the binary value of the vector.
  The binary value is Batteries' `Nat.ofBits`, which reads the vector as a binary number with
  privilege `i` worth `2 ^ i`. Since it is injective and grades have no ties, the ranks of a
  program's contracts are distinct, so each seat's choice is determined (`bestAt_eq`).
* `fillSeats` is the slot-by-slot choice of a program with slot-specific priorities, each seat in
  turn taking the available contract it ranks highest, with the seats' rankings `seatKey`. Pull
  request #28979 adds that choice to `MathlibExt` as `branchChoice`; a follow-up will define this
  choice function through `branchChoice` once #28979 merges.
* Privilege monotonicity compares the seat fillings from `Y ∪ {x'}` and from `Y ∪ {x}`, for two
  contracts of one student with `x'_T ≤ x_T`: until one of them is taken, the two fillings take the
  same contracts, and `x` ranks at every seat at least as high as `x'` (`seatKey_le_of_le`,
  `mem_fillSeats_insert`). Fairness holds because a contract whose student is never taken is
  available at every seat (`not_forall_seatKey_lt`), while a contract with a higher grade and at
  least as many privileges ranks higher at every seat (`seatKey_lt_of_le_of_lt`).
* The source's Theorem 1 states that the choice function is fair, for every set of contracts. On a
  set with several contracts of one student this can fail: a privileged student's contract claiming
  the privilege can take a reserved seat while her contract claiming nothing is rejected, although
  it has a higher grade than an unprivileged student's contract claiming nothing that takes the
  unreserved seat (the tests give such a set). The fairness statements here are towards students
  none of whose contracts is chosen, and of the chosen set on sets with at most one contract per
  student.
* A problem's reserved seats fit within each program's capacity (`reserve_feasible`); the
  multidimensional privileges choice function asks that they make it up exactly.

Public helpers: `PrivilegeVector`, `Contract`, `Problem`, `Report`, `Predicates`, `atProgram`,
`atProgramVector`, `students`, `OnePerStudent`, `IsAssigned`, `card_students_atProgramVector`,
`seatKey` and its lemmas, `bestAt` and its lemmas, `fillSeats` and its lemmas, and
`atProgram_insert`.

## References

* O. Aygün and I. Bó, *College admission with multidimensional privileges: The Brazilian
  affirmative action case*, American Economic Journal: Microeconomics 13(3) (2021), 1–28.
-/

@[expose] public section

namespace Domains.Economics.Matching.MultidimensionalPrivileges

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.Contracts

/-! ### The model -/

-- A vector of privileges: `t i` says whether privilege `i` is claimed (or can be claimed).
-- Vectors are compared componentwise.
abbrev PrivilegeVector (k : ℕ) := Fin k → Bool

-- A contract `(s, p, t)`: student `s`, program `p` and claimed privilege vector `t`.
abbrev Contract (S P : Type*) (k : ℕ) := S × P × PrivilegeVector k

-- A college admission problem with `k` privileges: grades, privileges, preferences, capacities
-- and reserved seats.
structure Problem (S P : Type*) (k : ℕ) where
  /-- The grade `θ_p(s)` of student `s` at program `p`. -/
  grade : P → S → ℝ
  -- No two students share a grade at the same program.
  grade_injective : ∀ p, Function.Injective (grade p)
  /-- The vector `t_s` of privileges student `s` is eligible to claim. -/
  privileges : S → PrivilegeVector k
  /-- Student `s`'s strict preference over programs and being unmatched (`none`); `lt a b` means
  that `a` is ranked strictly above `b`. -/
  pref : S → StrictTotalOrder (Option P)
  /-- The capacity `q_p` of program `p`. -/
  capacity : P → ℕ
  /-- The number `q^t_p` of seats of program `p` reserved for students claiming `t`. -/
  reserve : P → PrivilegeVector k → ℕ
  -- The reserved seats of each program fit within its capacity: `∑_t q^t_p ≤ q_p`.
  reserve_feasible : ∀ p, ∑ t, reserve p t ≤ capacity p

variable {S P : Type*} {k : ℕ}

-- The contracts of `Y` with program `p`.
def atProgram [DecidableEq P] (Y : Finset (Contract S P k)) (p : P) : Finset (Contract S P k) :=
  Y.filter fun x => x.2.1 = p

-- The contracts of `Y` with program `p` and vector `t`.
def atProgramVector [DecidableEq P] (Y : Finset (Contract S P k)) (p : P) (t : PrivilegeVector k) :
    Finset (Contract S P k) :=
  Y.filter fun x => x.2.1 = p ∧ x.2.2 = t

-- The students with a contract in `Y`.
def students [DecidableEq S] (Y : Finset (Contract S P k)) : Finset S :=
  Y.image Prod.fst

-- `Y` has at most one contract per student.
def OnePerStudent (Y : Finset (Contract S P k)) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, x.1 = y.1 → x = y

-- The program `o` (or `none`) is the one student `s` holds in `Y`: `s` has no contract in `Y`
-- and `o = none`, or `s` has a contract in `Y` with program `o`.
def IsAssigned (Y : Finset (Contract S P k)) (s : S) (o : Option P) : Prop :=
  (o = none ∧ ∀ x ∈ Y, x.1 ≠ s) ∨ ∃ x ∈ Y, x.1 = s ∧ o = some x.2.1

-- A report of a student: a strict preference over programs and being unmatched, and a vector.
abbrev Report (P : Type*) (k : ℕ) := StrictTotalOrder (Option P) × PrivilegeVector k

-- The predicates of a college admission problem with multidimensional privileges, each with its
-- defining characterization. See `collegeAdmissionPredicates`.
structure Predicates [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]
    (M : Problem S P k) where
  /-- Valid contracts. -/
  IsValid : Contract S P k → Prop
  isValid_iff : ∀ x, IsValid x ↔ x.2.2 ≤ M.privileges x.1
  /-- The set `X` of valid contracts. -/
  validContracts : Finset (Contract S P k)
  mem_validContracts : ∀ x, x ∈ validContracts ↔ IsValid x
  /-- Allocations. -/
  IsAllocation : Finset (Contract S P k) → Prop
  isAllocation_iff : ∀ Y, IsAllocation Y ↔ Y ⊆ validContracts ∧ OnePerStudent Y ∧
    ∀ p, (atProgram Y p).card ≤ M.capacity p
  /-- Choice functions of a program. -/
  IsChoiceFunction : P → ChoiceFn (Contract S P k) → Prop
  isChoiceFunction_iff : ∀ p C, IsChoiceFunction p C ↔ ∀ Y ⊆ validContracts,
    (∀ x ∈ C.choose Y, x.2.1 = p) ∧ (C.choose Y).card ≤ M.capacity p ∧ OnePerStudent (C.choose Y)
  /-- Privilege monotonic choice functions. -/
  IsPrivilegeMonotonic : P → ChoiceFn (Contract S P k) → Prop
  isPrivilegeMonotonic_iff : ∀ p C, IsPrivilegeMonotonic p C ↔ ∀ Y ⊆ validContracts, ∀ s,
    (∀ x ∈ Y, x.1 ≠ s) → (s, p, M.privileges s) ∉ C.choose (insert (s, p, M.privileges s) Y) →
      ∀ t ≤ M.privileges s, (s, p, t) ∉ C.choose (insert (s, p, t) Y)
  /-- Fair chosen sets: `IsFairChoiceSet p Y Z` says that `Z`, chosen from `Y` by `p`, is fair. -/
  IsFairChoiceSet : P → Finset (Contract S P k) → Finset (Contract S P k) → Prop
  isFairChoiceSet_iff : ∀ p Y Z, IsFairChoiceSet p Y Z ↔ ∀ x ∈ atProgram Y p, x ∉ Z →
    ∀ y ∈ Z, M.grade p x.1 < M.grade p y.1 ∨ ¬ y.2.2 ≤ x.2.2
  /-- Fair choice functions. -/
  IsFairChoice : P → ChoiceFn (Contract S P k) → Prop
  isFairChoice_iff : ∀ p C, IsFairChoice p C ↔ ∀ Y ⊆ validContracts,
    IsFairChoiceSet p Y (C.choose Y)
  /-- Fair allocations. -/
  IsFairAllocation : Finset (Contract S P k) → Prop
  isFairAllocation_iff : ∀ Y, IsFairAllocation Y ↔ ∀ x ∈ Y, ∀ y ∈ Y,
    (M.pref x.1).lt (some y.2.1) (some x.2.1) →
      M.grade y.2.1 x.1 < M.grade y.2.1 y.1 ∨ ¬ y.2.2 ≤ x.2.2
  /-- Choice functions that legalistically satisfy the affirmative action objectives. -/
  IsLegalistic : P → ChoiceFn (Contract S P k) → Prop
  isLegalistic_iff : ∀ p C, IsLegalistic p C ↔ ∀ Y ⊆ validContracts, (∀ x ∈ Y, x.2.1 = p) →
    OnePerStudent Y → ∀ t, min (M.reserve p t) (atProgramVector Y p t).card ≤
      (C.choose Y ∩ atProgramVector Y p t).card
  /-- Choice functions that satisfy the affirmative action objectives in spirit. -/
  IsInSpirit : P → ChoiceFn (Contract S P k) → Prop
  isInSpirit_iff : ∀ p C, IsInSpirit p C ↔ ∀ Y ⊆ validContracts, (∀ x ∈ Y, x.2.1 = p) →
    OnePerStudent Y → ∀ t,
      ∑ t' ∈ univ.filter (fun t' => t ≤ t'), min (M.reserve p t') (atProgramVector Y p t').card ≤
        ∑ t' ∈ univ.filter (fun t' => t ≤ t'), (C.choose Y ∩ atProgramVector Y p t').card
  /-- Sets of contracts that satisfy weakly disadvantaged minorities. -/
  WeaklyDisadvantagedMinorities : Finset (Contract S P k) → Prop
  weaklyDisadvantagedMinorities_iff : ∀ Y, WeaklyDisadvantagedMinorities Y ↔ ∀ p t,
    M.reserve p t < (atProgramVector Y p t).card → ∀ s ∈ students (atProgramVector Y p t),
      ((students (atProgramVector Y p t)).filter (fun s' => M.grade p s < M.grade p s')).card =
        M.reserve p t →
      ∀ t', t' ≤ t → t' ≠ t → ∀ s' ∈ students (atProgramVector Y p t'), M.grade p s < M.grade p s'
  /-- Stable allocations under the students' preferences and the choice functions `C`. -/
  IsStable : (P → ChoiceFn (Contract S P k)) → Finset (Contract S P k) → Prop
  isStable_iff : ∀ C Y, IsStable C Y ↔ IsAllocation Y ∧
    (∀ y ∈ Y, (M.pref y.1).lt (some y.2.1) none) ∧ (∀ p, (C p).choose Y = atProgram Y p) ∧
    ¬ ∃ x ∈ validContracts, x ∉ Y ∧
      x ∈ (C x.2.1).choose (insert x (Y.filter fun y => y.1 ≠ x.1)) ∧
      (∀ y ∈ Y, y.1 = x.1 → (M.pref x.1).lt (some x.2.1) (some y.2.1)) ∧
      ((∀ y ∈ Y, y.1 ≠ x.1) → (M.pref x.1).lt (some x.2.1) none)
  /-- Mechanisms: maps from report profiles to allocations. -/
  IsMechanism : ((S → Report P k) → Finset (Contract S P k)) → Prop
  isMechanism_iff : ∀ ψ, IsMechanism ψ ↔
    ∀ δ : S → Report P k, (∀ s, (δ s).2 ≤ M.privileges s) → IsAllocation (ψ δ)
  /-- Incentive compatible mechanisms. -/
  IsIncentiveCompatible : ((S → Report P k) → Finset (Contract S P k)) → Prop
  isIncentiveCompatible_iff : ∀ ψ, IsIncentiveCompatible ψ ↔ IsMechanism ψ ∧
    ∀ (δ : S → Report P k), (∀ s, (δ s).2 ≤ M.privileges s) → ∀ (s : S) (d : Report P k),
      d.2 ≤ M.privileges s → ∀ o o' : Option P,
        IsAssigned (ψ (Function.update δ s d)) s o' →
        IsAssigned (ψ (Function.update δ s (M.pref s, M.privileges s))) s o →
        ¬ (M.pref s).lt o' o

/-- **College admission with multidimensional privileges.** Returns the `Predicates` of a college
admission problem `M` with `k` privileges; the problem is introduced here for `k` privileges, and
the source's model is `k = 3` (public high school, minority and low income). There are finite sets
`S` of students and `P` of programs. Program `p` has capacity $q_p$ (`M.capacity p`) and reserves
$q^t_p$ seats (`M.reserve p t`) for students claiming the privilege vector $t \in \{0, 1\}^k$,
disjoint groups of seats within its capacity: $\sum_t q^t_p \le q_p$ (`M.reserve_feasible`).
Student `s` has a grade $\theta_p(s)$ (`M.grade p s`) at every program `p`, with no two students
sharing a grade at the same program, a vector $t_s$ (`M.privileges s`) of privileges she is
eligible to claim, and a strict preference $\succ^*_s$ over programs and being unmatched
(`M.pref s`, with `none` for being unmatched; `lt a b` means that `a` is ranked above `b`). Vectors
are compared componentwise, and $t' < t$ means $t' \le t$ and $t' \ne t$.

A contract $x = (s, p, t)$ is *valid* if $t \le t_s$; $x_S$, $x_P$ and $x_T$ are its student,
program and vector, and $X$ is the set of valid contracts. For a set $Y$ of contracts, $Y_p$
(`atProgram Y p`) is the set of its contracts with program $p$, $Y_{p,t}$ (`atProgramVector Y p t`)
the set of those with vector $t$, and $s(Y)$ (`students Y`) the set of students with a contract in
$Y$. A student is indifferent between contracts with the same program, and a program's choice
function is a `ChoiceFn`, which chooses a subset of every set of contracts. The returned predicates
are defined by:

- `IsValid x` iff $x_T \le t_{x_S}$, and `validContracts` is the set $X$ of valid contracts;
- `IsAllocation Y` iff $Y \subseteq X$, $Y$ has at most one contract per student
  (`OnePerStudent Y`) and at most $q_p$ contracts with each program $p$;
- `IsChoiceFunction p C` iff for every $Y \subseteq X$, the contracts of $C(Y)$ have program $p$,
  $|C(Y)| \le q_p$ and $C(Y)$ has at most one contract per student;
- `IsPrivilegeMonotonic p C` iff for every $Y \subseteq X$ and every student $s$ with no contract
  in $Y$, $(s, p, t_s) \notin C(Y \cup \{(s, p, t_s)\})$ implies
  $(s, p, t') \notin C(Y \cup \{(s, p, t')\})$ for every $t' \le t_s$;
- `IsFairChoiceSet p Y Z` iff every $x \in Y_p \setminus Z$ and $y \in Z$ have
  $\theta_p(y_S) > \theta_p(x_S)$ or $x_T \not\ge y_T$; `IsFairChoice p C` iff $C(Y)$, chosen from
  $Y$, is fair in this sense for every $Y \subseteq X$;
- `IsFairAllocation Y` iff all $x, y \in Y$ with $y_P \succ^*_{x_S} x_P$ have
  $\theta_{y_P}(y_S) > \theta_{y_P}(x_S)$ or $x_T \not\ge y_T$;
- `IsLegalistic p C` (legalistically satisfying the affirmative action objectives) iff
  $|C(Y) \cap Y_{p,t}| \ge \min\{q^t_p, |Y_{p,t}|\}$ for every vector $t$ and every $Y \subseteq X$
  whose contracts all have program $p$ and which has at most one contract per student;
- `IsInSpirit p C` (satisfying the affirmative action objectives in spirit) iff
  $\sum_{t' \ge t} |C(Y) \cap Y_{p,t'}| \ge \sum_{t' \ge t} \min\{q^{t'}_p, |Y_{p,t'}|\}$ for every
  vector $t$ and every such $Y$;
- `WeaklyDisadvantagedMinorities Y` iff for every program $p$ and vector $t$ with
  $|Y_{p,t}| > q^t_p$, the student of $s(Y_{p,t})$ with the $(q^t_p + 1)$-th highest grade at $p$,
  that is, with exactly $q^t_p$ students of $s(Y_{p,t})$ graded higher, has a lower grade at $p$
  than every student of $s(Y_{p,t'})$ for every $t' < t$;
- `IsStable C Y` for choice functions $(C_p)$ iff $Y$ is an allocation, every student weakly
  prefers her contract in $Y$ to the null contract (every contract of $Y$ has a program she ranks
  above being unmatched), $C_p(Y) = Y_p$ for every program $p$, and no valid contract
  $x \notin Y$ has $x \in C_{x_P}((Y \setminus Y_{x_S}) \cup \{x\})$ while its student prefers
  $x_P$ to her program in $Y$, or to being unmatched if she has no contract in $Y$;
- `IsMechanism ψ` iff $\psi$ selects an allocation $\psi(\delta)$ for every profile $\delta$ of
  reports, each a strict preference over programs and being unmatched together with a vector
  $t \le t_s$;
- `IsIncentiveCompatible ψ` iff $\psi$ is a mechanism and no student $s$ and reports $\delta$ of
  the others give $s$, by some report $\delta'_s$, a program (or being unmatched) that she prefers
  under $\succ^*_s$ to the one she gets by reporting $(\succ^*_s, t_s)$ (`IsAssigned`).

The individual-rationality clause of stability is stated with weak preference: the source's
Definition 5 (i) (Section III) requires every student to strictly prefer her contracts in $Y$ to
the null contract, under which no student could be unmatched.

Source: Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The
Brazilian affirmative action case", American Economic Journal: Microeconomics 13(3) (2021), 1–28;
read in the authors' accepted manuscript: Section III (the model) and Definitions 1–7. The source
states the legalistic and in-spirit conditions for every set of contracts; they are stated here for
sets of contracts with one program and at most one contract per student.
<https://doi.org/10.1257/mic.20170364> -/
def collegeAdmissionPredicates [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]
    (M : Problem S P k) : Predicates M :=
  let X : Finset (Contract S P k) := univ.filter fun x => x.2.2 ≤ M.privileges x.1
  let alloc : Finset (Contract S P k) → Prop := fun Y =>
    Y ⊆ X ∧ OnePerStudent Y ∧ ∀ p, (atProgram Y p).card ≤ M.capacity p
  let fairSet : P → Finset (Contract S P k) → Finset (Contract S P k) → Prop := fun p Y Z =>
    ∀ x ∈ atProgram Y p, x ∉ Z → ∀ y ∈ Z, M.grade p x.1 < M.grade p y.1 ∨ ¬ y.2.2 ≤ x.2.2
  let mech : ((S → Report P k) → Finset (Contract S P k)) → Prop := fun ψ =>
    ∀ δ : S → Report P k, (∀ s, (δ s).2 ≤ M.privileges s) → alloc (ψ δ)
  { IsValid := fun x => x.2.2 ≤ M.privileges x.1
    isValid_iff := fun _ => Iff.rfl
    validContracts := X
    mem_validContracts := fun x => by simp [X]
    IsAllocation := alloc
    isAllocation_iff := fun _ => Iff.rfl
    IsChoiceFunction := fun p C => ∀ Y ⊆ X,
      (∀ x ∈ C.choose Y, x.2.1 = p) ∧ (C.choose Y).card ≤ M.capacity p ∧
        OnePerStudent (C.choose Y)
    isChoiceFunction_iff := fun _ _ => Iff.rfl
    IsPrivilegeMonotonic := fun p C => ∀ Y ⊆ X, ∀ s, (∀ x ∈ Y, x.1 ≠ s) →
      (s, p, M.privileges s) ∉ C.choose (insert (s, p, M.privileges s) Y) →
        ∀ t ≤ M.privileges s, (s, p, t) ∉ C.choose (insert (s, p, t) Y)
    isPrivilegeMonotonic_iff := fun _ _ => Iff.rfl
    IsFairChoiceSet := fairSet
    isFairChoiceSet_iff := fun _ _ _ => Iff.rfl
    IsFairChoice := fun p C => ∀ Y ⊆ X, fairSet p Y (C.choose Y)
    isFairChoice_iff := fun _ _ => Iff.rfl
    IsFairAllocation := fun Y => ∀ x ∈ Y, ∀ y ∈ Y,
      (M.pref x.1).lt (some y.2.1) (some x.2.1) →
        M.grade y.2.1 x.1 < M.grade y.2.1 y.1 ∨ ¬ y.2.2 ≤ x.2.2
    isFairAllocation_iff := fun _ => Iff.rfl
    IsLegalistic := fun p C => ∀ Y ⊆ X, (∀ x ∈ Y, x.2.1 = p) → OnePerStudent Y → ∀ t,
      min (M.reserve p t) (atProgramVector Y p t).card ≤ (C.choose Y ∩ atProgramVector Y p t).card
    isLegalistic_iff := fun _ _ => Iff.rfl
    IsInSpirit := fun p C => ∀ Y ⊆ X, (∀ x ∈ Y, x.2.1 = p) → OnePerStudent Y → ∀ t,
      ∑ t' ∈ univ.filter (fun t' => t ≤ t'), min (M.reserve p t') (atProgramVector Y p t').card ≤
        ∑ t' ∈ univ.filter (fun t' => t ≤ t'), (C.choose Y ∩ atProgramVector Y p t').card
    isInSpirit_iff := fun _ _ => Iff.rfl
    WeaklyDisadvantagedMinorities := fun Y => ∀ p t,
      M.reserve p t < (atProgramVector Y p t).card → ∀ s ∈ students (atProgramVector Y p t),
        ((students (atProgramVector Y p t)).filter (fun s' => M.grade p s < M.grade p s')).card =
          M.reserve p t →
        ∀ t', t' ≤ t → t' ≠ t → ∀ s' ∈ students (atProgramVector Y p t'),
          M.grade p s < M.grade p s'
    weaklyDisadvantagedMinorities_iff := fun _ => Iff.rfl
    IsStable := fun C Y => alloc Y ∧ (∀ y ∈ Y, (M.pref y.1).lt (some y.2.1) none) ∧
      (∀ p, (C p).choose Y = atProgram Y p) ∧
      ¬ ∃ x ∈ X, x ∉ Y ∧ x ∈ (C x.2.1).choose (insert x (Y.filter fun y => y.1 ≠ x.1)) ∧
        (∀ y ∈ Y, y.1 = x.1 → (M.pref x.1).lt (some x.2.1) (some y.2.1)) ∧
        ((∀ y ∈ Y, y.1 ≠ x.1) → (M.pref x.1).lt (some x.2.1) none)
    isStable_iff := fun _ _ => Iff.rfl
    IsMechanism := mech
    isMechanism_iff := fun _ => Iff.rfl
    IsIncentiveCompatible := fun ψ => mech ψ ∧
      ∀ (δ : S → Report P k), (∀ s, (δ s).2 ≤ M.privileges s) → ∀ (s : S) (d : Report P k),
        d.2 ≤ M.privileges s → ∀ o o' : Option P,
          IsAssigned (ψ (Function.update δ s d)) s o' →
          IsAssigned (ψ (Function.update δ s (M.pref s, M.privileges s))) s o →
          ¬ (M.pref s).lt o' o
    isIncentiveCompatible_iff := fun _ => Iff.rfl }

/-! ### No choice rule is fair and legalistic when weakly disadvantaged minorities fails -/

section Impossibility

variable [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]

omit [Fintype S] [Fintype P] in
-- The contracts of `Y` with program `p` and vector `t` are determined by their students.
theorem card_students_atProgramVector (Y : Finset (Contract S P k)) (p : P) (t : PrivilegeVector k)
    (q : S → Prop) [DecidablePred q] :
    ((atProgramVector Y p t).filter fun y => q y.1).card =
      ((students (atProgramVector Y p t)).filter q).card := by
  unfold students
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  intro x hx y hy hxy
  simp only [coe_filter, Set.mem_ofPred_eq, atProgramVector, mem_filter] at hx hy
  obtain ⟨xs, xp, xt⟩ := x
  obtain ⟨ys, yp, yt⟩ := y
  simp only at hxy hx hy
  rw [hxy, hx.1.2.1, hx.1.2.2, hy.1.2.1, hy.1.2.2]

/-- **No choice rule is both fair and legalistic when weakly disadvantaged minorities fails.** In a
college admission problem `M` with multidimensional privileges (`collegeAdmissionPredicates`), let
the reserved seats of program `p` make up its capacity, $\sum_t q^t_p = q_p$. Let a finite set $Y$
of contracts, not necessarily all valid, violate weakly disadvantaged minorities at `p` through
vectors $t' < t$: the student $s_0$ of $s(Y_{p,t})$ with the $(q^t_p + 1)$-th highest grade at `p`
(exactly $q^t_p$ students of $s(Y_{p,t})$ are graded higher) has a higher grade at `p` than the
student of a contract $x' \in Y_{p,t'}$. Let $Y' \subseteq X$ be a set of contracts with program `p`
and at most one contract per student, consisting of the $q^t_p + 1$ top-grade contracts of $Y_{p,t}$
(those whose students are graded at least as high as $s_0$), $q^{t'}_p$ contracts with vector $t'$
including $x'$, and $q^{t''}_p$ contracts with vector $t''$ for every other vector $t''$. Then no
choice function of `p` is fair and legalistically satisfies the affirmative action objectives.

The source's hypothesis $|X_{p,t}| \ge q^t_p$ for every `t`, and the conditions
$|Y_{p,t}| > q^t_p$ and $q^{t'}_p \ge 1$, follow from these assumptions and are not assumed.

Source: Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The
Brazilian affirmative action case", American Economic Journal: Microeconomics 13(3) (2021), 1–28;
read in the authors' accepted manuscript: Proposition 2 (Section IV) and its proof (Appendix),
which states it for every problem with $|X_{p,t}| \ge q^t_p$ for all `p` and `t` and takes the set
$Y'$ for granted; the assumptions on $Y'$, the sum of the reserved seats and the student $s_0$ make
explicit what its proof uses. <https://doi.org/10.1257/mic.20170364> -/
theorem not_exists_fair_legalistic (M : Problem S P k) (p : P)
    (hcap : ∑ t, M.reserve p t = M.capacity p)
    {Y : Finset (Contract S P k)} {t t' : PrivilegeVector k} (htt' : t' ≤ t) (hne : t' ≠ t)
    {s₀ : S} (hs₀ : s₀ ∈ students (atProgramVector Y p t))
    (hrank : ((students (atProgramVector Y p t)).filter
      (fun s => M.grade p s₀ < M.grade p s)).card = M.reserve p t)
    {x' : Contract S P k} (hx' : x' ∈ atProgramVector Y p t') (hlow : M.grade p x'.1 < M.grade p s₀)
    {Y' : Finset (Contract S P k)} (hY'X : Y' ⊆ (collegeAdmissionPredicates M).validContracts)
    (hY'p : ∀ y ∈ Y', y.2.1 = p) (hY'one : OnePerStudent Y')
    (hY't : atProgramVector Y' p t =
      (atProgramVector Y p t).filter (fun y => M.grade p s₀ ≤ M.grade p y.1))
    (hx'Y' : x' ∈ Y') (hY't' : (atProgramVector Y' p t').card = M.reserve p t')
    (hY'other : ∀ t'', t'' ≠ t → t'' ≠ t' → (atProgramVector Y' p t'').card = M.reserve p t'') :
    ¬ ∃ C : ChoiceFn (Contract S P k), (collegeAdmissionPredicates M).IsChoiceFunction p C ∧
      (collegeAdmissionPredicates M).IsFairChoice p C ∧
      (collegeAdmissionPredicates M).IsLegalistic p C := by
  rintro ⟨C, hC, hfair, hlegal⟩
  rw [(collegeAdmissionPredicates M).isChoiceFunction_iff] at hC
  rw [(collegeAdmissionPredicates M).isFairChoice_iff] at hfair
  rw [(collegeAdmissionPredicates M).isLegalistic_iff] at hlegal
  obtain ⟨hCp, hCcard, -⟩ := hC Y' hY'X
  have hleg := hlegal Y' hY'X hY'p hY'one
  have hsub : C.choose Y' ⊆ Y' := C.choose_subset Y'
  -- every contract of `Y'` with a vector other than `t` is chosen
  have hall : ∀ t'', t'' ≠ t → atProgramVector Y' p t'' ⊆ C.choose Y' := by
    intro t'' ht''
    have hc : (atProgramVector Y' p t'').card = M.reserve p t'' := by
      by_cases h : t'' = t'
      · rw [h]
        exact hY't'
      · exact hY'other t'' ht'' h
    have h1 := hleg t''
    rw [hc, min_self] at h1
    have heq : C.choose Y' ∩ atProgramVector Y' p t'' = atProgramVector Y' p t'' :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc]; exact h1)
    intro x hx
    rw [← heq] at hx
    exact (Finset.mem_inter.1 hx).1
  -- the chosen contracts, counted by vector
  have hfib : ∀ t'', (C.choose Y').filter (fun x => x.2.2 = t'') =
      C.choose Y' ∩ atProgramVector Y' p t'' := by
    intro t''
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, atProgramVector]
    constructor
    · rintro ⟨hx, hxt⟩
      exact ⟨hx, hsub hx, hCp x hx, hxt⟩
    · rintro ⟨hx, -, -, hxt⟩
      exact ⟨hx, hxt⟩
  have hsum : (C.choose Y').card = ∑ t'', (C.choose Y' ∩ atProgramVector Y' p t'').card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x.2.2) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun t'' _ => by rw [hfib]
  have hrest : ∀ t'' ∈ univ.erase t, (C.choose Y' ∩ atProgramVector Y' p t'').card =
      M.reserve p t'' := by
    intro t'' ht''
    have ht''t := Finset.ne_of_mem_erase ht''
    rw [Finset.inter_eq_right.2 (hall t'' ht''t)]
    by_cases h : t'' = t'
    · rw [h]
      exact hY't'
    · exact hY'other t'' ht''t h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Finset.sum_congr rfl hrest] at hsum
  rw [← hcap, ← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hCcard
  -- `Y'` has `q^t_p + 1` contracts with vector `t`
  have hYt : (atProgramVector Y' p t).card = M.reserve p t + 1 := by
    rw [hY't, card_students_atProgramVector Y p t (fun s => M.grade p s₀ ≤ M.grade p s)]
    have hins : (students (atProgramVector Y p t)).filter (fun s => M.grade p s₀ ≤ M.grade p s) =
        insert s₀ ((students (atProgramVector Y p t)).filter
          (fun s => M.grade p s₀ < M.grade p s)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hs, hle⟩
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inr ⟨hs, hlt⟩
        · exact Or.inl (M.grade_injective p heq).symm
      · rintro (rfl | ⟨hs, hlt⟩)
        · exact ⟨hs₀, le_refl _⟩
        · exact ⟨hs, hlt.le⟩
    rw [hins, Finset.card_insert_of_notMem (by simp), hrank]
  -- so some contract `z` with vector `t` is rejected
  obtain ⟨z, hz, hzC⟩ : ∃ z ∈ atProgramVector Y' p t, z ∉ C.choose Y' := by
    by_contra h
    push Not at h
    have : C.choose Y' ∩ atProgramVector Y' p t = atProgramVector Y' p t :=
      Finset.inter_eq_right.2 h
    rw [this, hYt] at hsum
    have he : (∑ x ∈ univ.erase t, M.reserve p x) = (univ.erase t).sum (M.reserve p) := rfl
    omega
  -- and `x'` is chosen
  have hx't : x'.2.2 = t' := (Finset.mem_filter.1 hx').2.2
  have hx'C : x' ∈ C.choose Y' :=
    hall t' hne (Finset.mem_filter.2 ⟨hx'Y', hY'p x' hx'Y', hx't⟩)
  have hzY : z ∈ atProgram Y' p := by
    simp only [atProgramVector, Finset.mem_filter] at hz
    exact Finset.mem_filter.2 ⟨hz.1, hz.2.1⟩
  have hzt : z.2.2 = t := (Finset.mem_filter.1 hz).2.2
  have hzgrade : M.grade p s₀ ≤ M.grade p z.1 := by
    rw [hY't] at hz
    exact (Finset.mem_filter.1 hz).2
  rcases hfair Y' hY'X z hzY hzC x' hx'C with h | h
  · linarith
  · exact h (hx't ▸ hzt ▸ htt')

end Impossibility

/-! ### Multidimensional privileges choice functions -/

section Choice

-- Batteries' `Nat.ofBits`, the binary value `∑ᵢ tᵢ 2^i` of a vector, is injective.
private theorem ofBits_injective {k : ℕ} : Function.Injective (Nat.ofBits (n := k)) :=
  fun f g h => funext fun i => by
    have := congrArg (fun m => m.testBit i) h
    simpa [Nat.testBit_ofBits_lt _ _ i.isLt] using this

-- Claiming more privileges does not lower the binary value.
private theorem ofBits_mono : ∀ {n : ℕ} {f g : Fin n → Bool}, f ≤ g → Nat.ofBits f ≤ Nat.ofBits g
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    rw [Nat.ofBits_succ, Nat.ofBits_succ]
    have h1 : Nat.ofBits (f ∘ Fin.succ) ≤ Nat.ofBits (g ∘ Fin.succ) := ofBits_mono fun i => h i.succ
    have h2 : (f 0).toNat ≤ (g 0).toNat := by
      have h0 : f 0 ≤ g 0 := h 0
      revert h0
      cases f 0 <;> cases g 0 <;> decide
    omega

-- The rank of the contract `x` at a seat of `p` reserved for `t`, larger being better: first the
-- contracts whose vector is at least `t`, then the others by decreasing binary value of their
-- vector; within a class by grade at `p`, and for one student by the binary value of the vector.
def seatKey (M : Problem S P k) (p : P) (t : PrivilegeVector k) (x : Contract S P k) :
    Lex (ℕ × Lex (ℝ × ℕ)) :=
  toLex (if t ≤ x.2.2 then 2 ^ k else Nat.ofBits x.2.2,
    toLex (M.grade p x.1, Nat.ofBits x.2.2))

-- Two contracts with program `p` and the same rank at a seat of `p` are equal.
theorem eq_of_seatKey_eq (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    {x y : Contract S P k} (hx : x.2.1 = p) (hy : y.2.1 = p)
    (h : seatKey M p t x = seatKey M p t y) : x = y := by
  unfold seatKey at h
  have h2 := congrArg (fun z => (ofLex (ofLex z).2)) h
  simp only [ofLex_toLex, Prod.mk.injEq] at h2
  obtain ⟨hg, hv⟩ := h2
  have hs := M.grade_injective p hg
  have ht := ofBits_injective hv
  obtain ⟨xs, xp, xt⟩ := x
  obtain ⟨ys, yp, yt⟩ := y
  simp only at hx hy hs ht ⊢
  rw [hs, ht, hx, hy]

-- For one student, claiming more privileges ranks at least as high at every seat.
theorem seatKey_le_of_le (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    {x x' : Contract S P k} (hs : x'.1 = x.1) (h : x'.2.2 ≤ x.2.2) :
    seatKey M p t x' ≤ seatKey M p t x := by
  unfold seatKey
  have hv := ofBits_mono h
  have h1 := Nat.ofBits_lt_two_pow x'.2.2
  rw [Prod.Lex.toLex_le_toLex]
  by_cases ha : t ≤ x'.2.2
  · have hb : t ≤ x.2.2 := le_trans ha h
    simp only [ha, hb, ↓reduceIte, lt_self_iff_false, true_and, false_or]
    rw [Prod.Lex.toLex_le_toLex, hs]
    exact Or.inr ⟨rfl, hv⟩
  · simp only [ha, ↓reduceIte]
    by_cases hb : t ≤ x.2.2
    · simp only [hb, ↓reduceIte]
      exact Or.inl h1
    · simp only [hb, ↓reduceIte]
      rcases hv.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        rw [Prod.Lex.toLex_le_toLex, hs, heq]
        exact Or.inr ⟨rfl, le_refl _⟩

-- A contract whose vector is at least another's and whose student has a higher grade ranks higher
-- at every seat.
theorem seatKey_lt_of_le_of_lt (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    {x y : Contract S P k} (h : y.2.2 ≤ x.2.2) (hg : M.grade p y.1 < M.grade p x.1) :
    seatKey M p t y < seatKey M p t x := by
  unfold seatKey
  have hv := ofBits_mono h
  have h1 := Nat.ofBits_lt_two_pow y.2.2
  rw [Prod.Lex.toLex_lt_toLex]
  by_cases ha : t ≤ y.2.2
  · have hb : t ≤ x.2.2 := le_trans ha h
    simp only [ha, hb, ↓reduceIte, lt_self_iff_false, true_and, false_or]
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl hg
  · simp only [ha, ↓reduceIte]
    by_cases hb : t ≤ x.2.2
    · simp only [hb, ↓reduceIte]
      exact Or.inl h1
    · simp only [hb, ↓reduceIte]
      rcases hv.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        rw [Prod.Lex.toLex_lt_toLex]
        exact Or.inl hg

-- The contract of a nonempty set ranked highest at a seat of `p` reserved for `t`.
noncomputable def bestAt (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    (A : Finset (Contract S P k)) (h : A.Nonempty) : Contract S P k :=
  Classical.choose (Finset.exists_max_image A (seatKey M p t) h)

-- The contract ranked highest belongs to the set.
theorem bestAt_mem (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    {A : Finset (Contract S P k)} (h : A.Nonempty) : bestAt M p t A h ∈ A :=
  (Classical.choose_spec (Finset.exists_max_image A (seatKey M p t) h)).1

-- Every contract of the set ranks at most as high as the one ranked highest.
theorem le_bestAt (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    {A : Finset (Contract S P k)} (h : A.Nonempty) {y : Contract S P k} (hy : y ∈ A) :
    seatKey M p t y ≤ seatKey M p t (bestAt M p t A h) :=
  (Classical.choose_spec (Finset.exists_max_image A (seatKey M p t) h)).2 y hy

-- Among contracts with program `p`, the one ranked highest is unique.
theorem bestAt_eq (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    {A : Finset (Contract S P k)} (h : A.Nonempty) (hA : ∀ y ∈ A, y.2.1 = p)
    {m : Contract S P k} (hm : m ∈ A) (hmax : ∀ y ∈ A, seatKey M p t y ≤ seatKey M p t m) :
    bestAt M p t A h = m :=
  eq_of_seatKey_eq M p t (hA _ (bestAt_mem M p t h)) (hA m hm)
    (le_antisymm (hmax _ (bestAt_mem M p t h)) (le_bestAt M p t h hm))

variable [DecidableEq S] [DecidableEq P]

-- Filling the seats `ts`, in this order, from the available contracts `A`: each seat takes the
-- available contract it ranks highest, if any, and the other contracts of its student become
-- unavailable.
noncomputable def fillSeats (M : Problem S P k) (p : P) :
    List (PrivilegeVector k) → Finset (Contract S P k) → Finset (Contract S P k)
  | [], _ => ∅
  | t :: ts, A =>
    if h : A.Nonempty then
      insert (bestAt M p t A h)
        (fillSeats M p ts (A.filter fun y => y.1 ≠ (bestAt M p t A h).1))
    else ∅

-- The first seat of a nonempty set of available contracts takes the one it ranks highest.
theorem fillSeats_cons (M : Problem S P k) (p : P) (t : PrivilegeVector k)
    (ts : List (PrivilegeVector k)) {A : Finset (Contract S P k)} (h : A.Nonempty) :
    fillSeats M p (t :: ts) A = insert (bestAt M p t A h)
      (fillSeats M p ts (A.filter fun y => y.1 ≠ (bestAt M p t A h).1)) := by
  rw [fillSeats]
  simp only [h, ↓reduceDIte]

-- The seats take only available contracts.
theorem fillSeats_subset (M : Problem S P k) (p : P) :
    ∀ (ts : List (PrivilegeVector k)) (A : Finset (Contract S P k)), fillSeats M p ts A ⊆ A
  | [], _ => by simp [fillSeats]
  | t :: ts, A => by
    by_cases h : A.Nonempty
    · rw [fillSeats_cons M p t ts h]
      exact Finset.insert_subset (bestAt_mem M p t h)
        ((fillSeats_subset M p ts _).trans (Finset.filter_subset _ _))
    · rw [fillSeats]
      simp only [h, ↓reduceDIte]
      exact Finset.empty_subset _

-- The seats take at most one contract each.
theorem card_fillSeats_le (M : Problem S P k) (p : P) :
    ∀ (ts : List (PrivilegeVector k)) (A : Finset (Contract S P k)),
      (fillSeats M p ts A).card ≤ ts.length
  | [], _ => by simp [fillSeats]
  | t :: ts, A => by
    by_cases h : A.Nonempty
    · rw [fillSeats_cons M p t ts h, List.length_cons]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_fillSeats_le M p ts _))
    · rw [fillSeats]
      simp only [h, ↓reduceDIte, Finset.card_empty]
      exact Nat.zero_le _

-- The seats take at most one contract of each student.
theorem onePerStudent_fillSeats (M : Problem S P k) (p : P) :
    ∀ (ts : List (PrivilegeVector k)) (A : Finset (Contract S P k)),
      OnePerStudent (fillSeats M p ts A)
  | [], _ => by simp [fillSeats, OnePerStudent]
  | t :: ts, A => by
    by_cases h : A.Nonempty
    · rw [fillSeats_cons M p t ts h]
      have hrest := onePerStudent_fillSeats M p ts (A.filter fun y => y.1 ≠ (bestAt M p t A h).1)
      have hnot : ∀ z ∈ fillSeats M p ts (A.filter fun y => y.1 ≠ (bestAt M p t A h).1),
          z.1 ≠ (bestAt M p t A h).1 := fun z hz =>
        (Finset.mem_filter.1 (fillSeats_subset M p ts _ hz)).2
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
      · rfl
      · exact absurd hxy.symm (hnot y hy)
      · exact absurd hxy (hnot x hx)
      · exact hrest x hx y hy hxy
    · rw [fillSeats]
      simp [h, OnePerStudent]

-- If a seat filling from `B` and a contract `x'` takes `x'`, then the filling from `B` and a
-- contract `x` of the same student claiming at least as many privileges takes `x`.
theorem mem_fillSeats_insert (M : Problem S P k) (p : P) :
    ∀ (ts : List (PrivilegeVector k)) (B : Finset (Contract S P k)) {x x' : Contract S P k},
      x.2.1 = p → x'.2.1 = p → (∀ y ∈ B, y.2.1 = p) → x'.1 = x.1 → x'.2.2 ≤ x.2.2 →
      (∀ y ∈ B, y.1 ≠ x.1) → x' ∈ fillSeats M p ts (insert x' B) →
        x ∈ fillSeats M p ts (insert x B)
  | [], _, _, _, _, _, _, _, _, _, h => by simp [fillSeats] at h
  | t :: ts, B, x, x', hxp, hx'p, hBp, hs, hle, hB, h => by
    have hne1 : (insert x B).Nonempty := Finset.insert_nonempty x B
    have hne2 : (insert x' B).Nonempty := Finset.insert_nonempty x' B
    have hA1 : ∀ y ∈ insert x B, y.2.1 = p := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hxp
      · exact hBp y hy
    have hA2 : ∀ y ∈ insert x' B, y.2.1 = p := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hx'p
      · exact hBp y hy
    rw [fillSeats_cons M p t ts hne2] at h
    rw [fillSeats_cons M p t ts hne1]
    set m1 := bestAt M p t (insert x B) hne1 with hm1
    set m2 := bestAt M p t (insert x' B) hne2 with hm2
    have hm1mem : m1 ∈ insert x B := bestAt_mem M p t hne1
    have hm2mem : m2 ∈ insert x' B := bestAt_mem M p t hne2
    rcases Finset.mem_insert.1 h with h | h
    · -- the seat takes `x'`, so it takes `x`
      have hkey : seatKey M p t x' ≤ seatKey M p t x := seatKey_le_of_le M p t hs hle
      have : m1 = x := by
        refine bestAt_eq M p t hne1 hA1 (Finset.mem_insert_self x B) fun y hy => ?_
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact le_refl _
        · have hle2 := le_bestAt M p t hne2 (Finset.mem_insert_of_mem hy)
          rw [← hm2, ← h] at hle2
          exact hle2.trans hkey
      exact Finset.mem_insert.2 (Or.inl this.symm)
    · -- the seat takes a contract of `B`
      have hx'm2 : x'.1 ≠ m2.1 := (Finset.mem_filter.1 (fillSeats_subset M p ts _ h)).2
      have hm2B : m2 ∈ B := by
        rcases Finset.mem_insert.1 hm2mem with heq | hm2B
        · exact absurd (congrArg Prod.fst heq.symm) hx'm2
        · exact hm2B
      by_cases hm1x : m1 = x
      · exact Finset.mem_insert.2 (Or.inl hm1x.symm)
      · have hm1B : m1 ∈ B := (Finset.mem_insert.1 hm1mem).resolve_left hm1x
        have hm12 : m1 = m2 := by
          refine bestAt_eq M p t hne1 hA1 (Finset.mem_insert_of_mem hm2B) fun y hy => ?_
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact (le_bestAt M p t hne1 (Finset.mem_insert_self _ B)).trans
              (le_bestAt M p t hne2 (Finset.mem_insert_of_mem hm1B))
          · exact le_bestAt M p t hne2 (Finset.mem_insert_of_mem hy)
        have hxm2 : x.1 ≠ m2.1 := hs ▸ hx'm2
        have hf1 : (insert x B).filter (fun y => y.1 ≠ m1.1) =
            insert x (B.filter fun y => y.1 ≠ m1.1) := by
          rw [Finset.filter_insert]
          simp only [hm12 ▸ hxm2, ne_eq, not_false_eq_true, ↓reduceIte]
        have hf2 : (insert x' B).filter (fun y => y.1 ≠ m2.1) =
            insert x' (B.filter fun y => y.1 ≠ m2.1) := by
          rw [Finset.filter_insert]
          simp only [hx'm2, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [hf2] at h
        refine Finset.mem_insert_of_mem ?_
        rw [hf1, hm12]
        exact mem_fillSeats_insert M p ts _ hxp hx'p
          (fun y hy => hBp y (Finset.mem_filter.1 hy).1) hs hle
          (fun y hy => hB y (Finset.mem_filter.1 hy).1) h

-- A contract available at every seat ranks below each chosen contract at the seat taking it.
theorem not_forall_seatKey_lt (M : Problem S P k) (p : P) :
    ∀ (ts : List (PrivilegeVector k)) (A : Finset (Contract S P k)) {x y : Contract S P k},
      x ∈ A → (∀ z ∈ fillSeats M p ts A, z.1 ≠ x.1) → y ∈ fillSeats M p ts A →
        ¬ ∀ t, seatKey M p t y < seatKey M p t x
  | [], _, _, _, _, _, hy => by simp [fillSeats] at hy
  | t :: ts, A, x, y, hx, hz, hy => by
    have hne : A.Nonempty := ⟨x, hx⟩
    rw [fillSeats_cons M p t ts hne] at hy hz
    intro hlt
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd (le_bestAt M p t hne hx) (not_le.2 (hlt t))
    · have hxm : x.1 ≠ (bestAt M p t A hne).1 := fun h =>
        hz _ (Finset.mem_insert_self _ _) h.symm
      exact not_forall_seatKey_lt M p ts _ (Finset.mem_filter.2 ⟨hx, hxm⟩)
        (fun z hz' => hz z (Finset.mem_insert_of_mem hz')) hy hlt

end Choice

section ChoiceFunction

variable [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]

-- Adding a contract with program `p` adds it to the contracts at `p`.
omit [Fintype S] [Fintype P] in
theorem atProgram_insert (Y : Finset (Contract S P k)) {p : P} {x : Contract S P k}
    (hx : x.2.1 = p) : atProgram (insert x Y) p = insert x (atProgram Y p) := by
  unfold atProgram
  rw [Finset.filter_insert]
  simp only [hx, ↓reduceIte]

/-- **Multidimensional privileges choice functions.** In a college admission problem `M` with `k`
privileges (`collegeAdmissionPredicates`), give each vector $t = (t_0, \dots, t_{k-1})$ the binary
value $v(t) = \sum_i t_i 2^i$ (`Nat.ofBits`), and let program `p` have reserved-seat numbers
$q^t_p \ge 0$ with $\sum_t q^t_p = q_p$; the $q^0_p$ seats for the zero vector are its unreserved
seats. Its seats, in an order of precedence, form the list `seats`, in which each vector `t` occurs
$q^t_p$ times. For a set `Y` of contracts, a seat reserved for `t` ranks the contracts of $Y_p$ as
follows (`seatKey`): first the contracts whose vector is at least `t`, then the remaining contracts,
in decreasing order of the binary value of their vector, a vector's contracts forming one class;
within a class, $(s, p, t')$ ranks above $(s', p, t'')$ if $\theta_p(s) > \theta_p(s')$, or $s = s'$
and $v(t') > v(t'')$. The multidimensional privileges choice function $C^{MCF}_p$ is the
slot-specific choice of `p` with these rankings (`fillSeats`): the seats are filled in their order
of precedence, each taking the available contract it ranks highest, if any (every contract of `p`
ranks above the null contract), after which the other contracts of that contract's student are no
longer available. It is a choice function of `p`, and $C^{MCF}_p(Y)$ is the seat filling from
$Y_p$.

Source: Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The
Brazilian affirmative action case", American Economic Journal: Microeconomics 13(3) (2021), 1–28;
read in the authors' accepted manuscript: Section VI.A, the slot-specific priorities of the
multidimensional privileges choice function, which orders vectors by "the number in the binary
base that they represent". <https://doi.org/10.1257/mic.20170364> -/
noncomputable def multidimensionalPrivilegesChoice (M : Problem S P k) (p : P)
    (seats : List (PrivilegeVector k)) (hseats : ∀ t, seats.count t = M.reserve p t)
    (hcap : ∑ t, M.reserve p t = M.capacity p) :
    { C : ChoiceFn (Contract S P k) // (collegeAdmissionPredicates M).IsChoiceFunction p C ∧
      ∀ Y, C.choose Y = fillSeats M p seats (atProgram Y p) } :=
  ⟨⟨fun Y => fillSeats M p seats (atProgram Y p),
      fun Y => (fillSeats_subset M p seats _).trans (Finset.filter_subset _ _)⟩,
    by
      rw [(collegeAdmissionPredicates M).isChoiceFunction_iff]
      intro Y _
      refine ⟨fun x hx => (Finset.mem_filter.1 (fillSeats_subset M p seats _ hx)).2, ?_,
        onePerStudent_fillSeats M p seats _⟩
      have hlen : seats.length = ∑ t, M.reserve p t := by
        rw [← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := univ)
          (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun t _ => by rw [Multiset.coe_count, hseats]
      exact (card_fillSeats_le M p seats _).trans (hlen.trans hcap).le,
    fun _ => rfl⟩

/-- **Privilege monotonicity and fairness towards students with no chosen contract.** Every
multidimensional privileges choice function $C^{MCF}_p$ (`multidimensionalPrivilegesChoice`) of a
college admission problem `M` with `k` privileges is privilege monotonic. Moreover, for every set
$Y \subseteq X$, every $x \in Y_p$ whose student has no contract in $C^{MCF}_p(Y)$ and every
$y \in C^{MCF}_p(Y)$, either $\theta_p(y_S) > \theta_p(x_S)$ or $x_T \not\ge y_T$. In particular
$C^{MCF}_p(Y)$ is fair whenever $Y$ has at most one contract per student.

Source: Orhan Aygün and Inácio Bó, "College admission with multidimensional privileges: The
Brazilian affirmative action case", American Economic Journal: Microeconomics 13(3) (2021), 1–28;
read in the authors' accepted manuscript: Theorem 1 (Section VI.A), its privilege monotonicity and
fairness parts, and their proof (Appendix). The source states that $C^{MCF}_p$ is fair, for every
`Y` without restriction; it is stated here for students none of whose contracts is chosen, the case
its proof gives.
<https://doi.org/10.1257/mic.20170364> -/
theorem multidimensionalPrivilegesChoice_privilegeMonotonic_fair (M : Problem S P k) (p : P)
    (seats : List (PrivilegeVector k)) (hseats : ∀ t, seats.count t = M.reserve p t)
    (hcap : ∑ t, M.reserve p t = M.capacity p) :
    (collegeAdmissionPredicates M).IsPrivilegeMonotonic p
        (multidimensionalPrivilegesChoice M p seats hseats hcap).1 ∧
      (∀ Y ⊆ (collegeAdmissionPredicates M).validContracts, ∀ x ∈ atProgram Y p,
        (∀ z ∈ (multidimensionalPrivilegesChoice M p seats hseats hcap).1.choose Y, z.1 ≠ x.1) →
        ∀ y ∈ (multidimensionalPrivilegesChoice M p seats hseats hcap).1.choose Y,
          M.grade p x.1 < M.grade p y.1 ∨ ¬ y.2.2 ≤ x.2.2) ∧
      ∀ Y ⊆ (collegeAdmissionPredicates M).validContracts, OnePerStudent Y →
        (collegeAdmissionPredicates M).IsFairChoiceSet p Y
          ((multidimensionalPrivilegesChoice M p seats hseats hcap).1.choose Y) := by
  set C := (multidimensionalPrivilegesChoice M p seats hseats hcap).1 with hCdef
  have hC : ∀ Y, C.choose Y = fillSeats M p seats (atProgram Y p) :=
    (multidimensionalPrivilegesChoice M p seats hseats hcap).2.2
  have hAp : ∀ (Y : Finset (Contract S P k)), ∀ y ∈ atProgram Y p, y.2.1 = p :=
    fun _ y hy => (Finset.mem_filter.1 hy).2
  -- fairness towards students none of whose contracts is chosen
  have hfair : ∀ Y ⊆ (collegeAdmissionPredicates M).validContracts, ∀ x ∈ atProgram Y p,
      (∀ z ∈ C.choose Y, z.1 ≠ x.1) → ∀ y ∈ C.choose Y,
        M.grade p x.1 < M.grade p y.1 ∨ ¬ y.2.2 ≤ x.2.2 := by
    intro Y _ x hx hz y hy
    by_contra h
    push Not at h
    have hyx : y.1 ≠ x.1 := hz y hy
    have hg : M.grade p y.1 < M.grade p x.1 :=
      lt_of_le_of_ne h.1 fun he => hyx (M.grade_injective p he)
    rw [hC] at hz hy
    exact not_forall_seatKey_lt M p seats _ hx hz hy
      fun t => seatKey_lt_of_le_of_lt M p t h.2 hg
  refine ⟨?_, hfair, ?_⟩
  · -- privilege monotonicity
    rw [(collegeAdmissionPredicates M).isPrivilegeMonotonic_iff]
    intro Y _ s hs hnot t' ht' hin
    apply hnot
    rw [hC, atProgram_insert Y rfl] at hin ⊢
    exact mem_fillSeats_insert M p seats (atProgram Y p) (x := (s, p, M.privileges s))
      (x' := (s, p, t')) rfl rfl (hAp Y) rfl ht'
      (fun y hy => hs y (Finset.mem_filter.1 hy).1) hin
  · -- fairness of the chosen set when each student has at most one contract
    intro Y hY hone
    rw [(collegeAdmissionPredicates M).isFairChoiceSet_iff]
    intro x hx hxC y hy
    refine hfair Y hY x hx (fun z hz hzx => hxC ?_) y hy
    have hzY : z ∈ Y := C.choose_subset Y hz
    rw [hone z hzY x (Finset.mem_filter.1 hx).1 hzx] at hz
    exact hz

end ChoiceFunction

end Domains.Economics.Matching.MultidimensionalPrivileges
