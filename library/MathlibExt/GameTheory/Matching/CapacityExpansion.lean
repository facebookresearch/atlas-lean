/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ResponsiveRuralHospitals
public import MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
public import MathlibExt.GameTheory.Matching.TwoSidedMatching
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# Capacity expansion in school choice

The capacity expansion problem of Bobbio, Carvalho, Lodi, Rios and Torrico. A clearinghouse adds
at most `B` seats to the schools of a school-choice instance and chooses a matching that is stable
for the expanded capacities and minimizes the sum, over the students, of the position of their
school on their preference list, with a penalty for each unassigned student.

## Main definitions

* `SchoolChoice`: a school-choice instance `⟨S, C, ≻, q⟩`.
* `SchoolChoice.feasiblePairs`: the pairs of a student and an element of the student's list.
* `SchoolChoice.rank`: the position of a school on a student's list.
* `SchoolChoice.IsMatching`, `SchoolChoice.IsStableMatching`: matchings and stable matchings.
* `SchoolChoice.expand`: the instance with expanded capacities.
* `SchoolChoice.cost`: the sum of the ranks of the students' assignments.
* `SchoolChoice.IsFeasibleExpansion`, `SchoolChoice.IsOptimalExpansion`: the feasible and the
  optimal solutions of the capacity expansion problem.

## Main results

* `SchoolChoice.exists_isOptimalExpansion`: the capacity expansion problem has an optimal
  solution.

## Implementation notes

A student's preference is main's `RuralHospitals.MPrefsSingle`, a strict total order on
`Option C` in which `none` is being unassigned, and a school is on a student's list when it is
acceptable in the sense of main's `RuralHospitals.Acceptable`. A matching is main's quota-feasible
`CollegeAdmissions.Assignment` that assigns each student an element of the student's list, and a
matching is stable when no pair blocks it in the sense of main's `CollegeAdmissions.Blocks`, for
the school orders extended by ranking an empty seat last (`RuralHospitals.withSingleLast`), so that
every student is acceptable to every school; the stable matchings are then main's stable
assignments (`SchoolChoice.isStableMatching_iff_isStable`). A school's order ranks all students,
where Bobbio, Carvalho, Lodi, Rios and Torrico let a school rank only the students who apply to it;
the order between students who do not both list the school never decides whether a pair blocks a
matching. The rank of a school that is not on a student's list is its position in the student's
ranking of all schools, and never enters the cost of a matching. Penalties are real numbers.

## References

* [F. Bobbio, M. Carvalho, A. Lodi, I. Rios and A. Torrico, *Capacity planning in stable
  matching* (Sections 3.1 and 3.2)][bobbio2024capacity]
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CapacityExpansion

open MathlibExt.Order RuralHospitals CollegeAdmissions

/-- **School-choice instance.** A school-choice instance $\Gamma = \langle S, C, \succ, q\rangle$
consists of a set $S$ of students, a set $C$ of schools, a strict total order $\succ_s$ of each
student $s$ over $C \cup \{\varnothing\}$, where $\varnothing$ is being unassigned and $x \succ_s y$
means that $s$ prefers $x$ to $y$, a strict total order $\succ_c$ of each school $c$ over the
students, where $s \succ_c s'$ means that $c$ ranks $s$ above $s'$, and a capacity $q_c$, a natural
number, for each school $c$.

Source: introduced here, for the school-choice instances of [F. Bobbio, M. Carvalho, A. Lodi, I.
Rios and A. Torrico, *Capacity planning in stable matching* (§3.1, pp. 8–9)][bobbio2024capacity],
where the sets of students and schools are finite and each school ranks only the students who apply
to it. -/
structure SchoolChoice (S C : Type*) where
  /-- Each student's strict preference over the schools and being unassigned, `none`. -/
  pref : MPrefsSingle S C
  /-- Each school's strict order over the students. -/
  priority : C → StrictTotalOrder S
  /-- Each school's capacity. -/
  capacity : C → ℕ

namespace SchoolChoice

variable {S C : Type*} (Γ : SchoolChoice S C)

/-- **Feasible pairs of a school-choice instance.** In a school-choice instance with students $S$,
schools $C$ and a strict preference $\succ_s$ of each student $s$ over $C \cup \{\varnothing\}$,
where $\varnothing$ is being unassigned, a school $c$ is acceptable to $s$ if
$c \succ_s \varnothing$, and student $s$'s list consists of the schools acceptable to $s$, followed
by $\varnothing$. The feasible pairs form the set $E \subseteq S \times (C \cup \{\varnothing\})$ of
the pairs $(s, x)$ with $x$ on $s$'s list: $x = \varnothing$, or $x$ is a school acceptable to $s$.

Source: introduced here, for the preference lists and the set of feasible pairs of [F. Bobbio, M.
Carvalho, A. Lodi, I. Rios and A. Torrico, *Capacity planning in stable matching* (§3.1,
p. 8)][bobbio2024capacity], where the sets of students and schools are finite. -/
def feasiblePairs : Set (S × Option C) :=
  {p | ∀ c ∈ p.2, Acceptable (Γ.pref p.1) c}

theorem mem_feasiblePairs {s : S} {x : Option C} :
    (s, x) ∈ Γ.feasiblePairs ↔ ∀ c ∈ x, Acceptable (Γ.pref s) c :=
  Iff.rfl

-- Being unassigned is on every student's list.
@[simp]
theorem none_mem_feasiblePairs (s : S) : (s, none) ∈ Γ.feasiblePairs :=
  fun _ h => absurd h (Option.not_mem_none _)

-- A school is on a student's list exactly when it is acceptable to the student.
@[simp]
theorem some_mem_feasiblePairs {s : S} {c : C} :
    (s, some c) ∈ Γ.feasiblePairs ↔ Acceptable (Γ.pref s) c :=
  ⟨fun h => h c rfl, fun h _ hd => Option.some_injective _ hd ▸ h⟩

-- The list of a student consists of the options that the student does not rank below being
-- unassigned.
theorem mem_feasiblePairs_iff_not_lt_none {s : S} {x : Option C} :
    (s, x) ∈ Γ.feasiblePairs ↔ ¬ (Γ.pref s).lt none x := by
  cases x with
  | none => exact iff_of_true (Γ.none_mem_feasiblePairs s) ((Γ.pref s).irrefl none)
  | some c =>
    rw [some_mem_feasiblePairs]
    exact not_acceptable_iff.not_right

/-- **Position of a school on a student's list.** In a school-choice instance with a finite set $C$
of schools and a strict preference $\succ_s$ of each student $s$ over $C \cup \{\varnothing\}$,
where $\varnothing$ is being unassigned, the rank $r_{s,c}$ of a school $c$ for a student $s$ is one
more than the number of schools $d$ with $d \succ_s c$. For a school $c$ on $s$'s list, a school
that $s$ prefers to being unassigned, it is the position of $c$ on the list: $r_{s,c} = 1$ when $c$
is $s$'s first choice.

Source: introduced here, for the positions $r_{s,c}$ of [F. Bobbio, M. Carvalho, A. Lodi, I. Rios
and A. Torrico, *Capacity planning in stable matching* (§3.1, p. 8, and footnote
5)][bobbio2024capacity], which are defined there for the schools on the student's list only. -/
noncomputable def rank [Fintype C] (s : S) (c : C) : ℕ :=
  open Classical in (Finset.univ.filter fun d => (Γ.pref s).lt (some d) (some c)).card + 1

-- A school has rank one for a student exactly when the student prefers no school to it.
theorem rank_eq_one_iff [Fintype C] {s : S} {c : C} :
    Γ.rank s c = 1 ↔ ∀ d, ¬ (Γ.pref s).lt (some d) (some c) := by
  classical
  simp [rank, Finset.filter_eq_empty_iff]

-- For a school on the student's list, the rank is one more than main's `prefRank` of the school
-- in the student's preference over the schools and being unassigned. For a school off the list,
-- `prefRank` also counts being unassigned, which the student prefers to it.
theorem rank_eq_prefRank_add_one [Fintype C] {s : S} {c : C} [DecidableRel (Γ.pref s).lt]
    (hc : Acceptable (Γ.pref s) c) :
    Γ.rank s c = StableMatchingDistribLattice.prefRank (Γ.pref s) (some c) + 1 := by
  classical
  unfold rank StableMatchingDistribLattice.prefRank
  congr 1
  have hnone : ¬ (Γ.pref s).lt none (some c) := fun h ↦ (Γ.pref s).irrefl _ ((Γ.pref s).trans h hc)
  rw [← Finset.card_map ⟨some, Option.some_injective C⟩]
  congr 1
  ext x
  cases x with
  | none => simp [hnone]
  | some d => simp

/-- **Matching of a school-choice instance.** In a school-choice instance with a finite set $S$ of
students, schools $C$, a strict preference $\succ_s$ of each student $s$ over
$C \cup \{\varnothing\}$, where $\varnothing$ is being unassigned, and capacities $q_c$, an
assignment $\mu$ of each student $s$ to an element $\mu(s)$ of $C \cup \{\varnothing\}$ with at most
$q_c$ students assigned to each school $c$ is a matching if it assigns each student $s$ an element
of $s$'s list: $\mu(s) = \varnothing$ or $\mu(s) \succ_s \varnothing$.

Source: introduced here, for the matchings of [F. Bobbio, M. Carvalho, A. Lodi, I. Rios and A.
Torrico, *Capacity planning in stable matching* (§3.1, p. 8)][bobbio2024capacity], where the sets of
students and schools are finite. -/
def IsMatching [Fintype S] (μ : Assignment S C Γ.capacity) : Prop :=
  ∀ s, (s, μ.assign s) ∈ Γ.feasiblePairs

/-- **Stable matching of a school-choice instance.** In a school-choice instance with a finite set
$S$ of students, schools $C$, a strict preference $\succ_s$ of each student $s$ over
$C \cup \{\varnothing\}$, where $\varnothing$ is being unassigned, a strict order $\succ_c$ of each
school $c$ over the students and capacities $q_c$, let $\mu$ be an assignment of each student $s$ to
an element $\mu(s)$ of $C \cup \{\varnothing\}$ with at most $q_c$ students at each school $c$, and
let $\mu(c)$ be the set of students assigned to $c$. A student $s$ and a school $c$ block $\mu$ if
$c \succ_s \mu(s)$ and either $|\mu(c)| < q_c$ or $s \succ_c s'$ for some $s' \in \mu(c)$. The
assignment $\mu$ is a stable matching if it is a matching, assigning each student $s$ an element of
$s$'s list, and no student and school block it; a school that blocks a matching with a student is
then on the student's list.

Source: introduced here, for the stable matchings of [F. Bobbio, M. Carvalho, A. Lodi, I. Rios and
A. Torrico, *Capacity planning in stable matching* (§3.1, pp. 8–9)][bobbio2024capacity], where the
sets of students and schools are finite and each school ranks only the students who apply to it. -/
def IsStableMatching [Fintype S] (μ : Assignment S C Γ.capacity) : Prop :=
  Γ.IsMatching μ ∧ ∀ s c, ¬ Blocks Γ.pref (fun c => withSingleLast (Γ.priority c)) μ s c

-- A student and a school block an assignment when the student prefers the school to their
-- assignment and the school has a free seat or ranks the student above one of its students.
theorem blocks_iff [Fintype S] {μ : Assignment S C Γ.capacity} {s : S} {c : C} :
    Blocks Γ.pref (fun c => withSingleLast (Γ.priority c)) μ s c ↔
      (Γ.pref s).lt (some c) (μ.assign s) ∧
        ((roster μ.assign c).card < Γ.capacity c ∨
          ∃ t, μ.assign t = some c ∧ (Γ.priority c).lt s t) :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.imp (fun h => h.1) id⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁, h₂.imp (fun h => ⟨h, trivial⟩) id⟩⟩

-- A stable matching is a stable assignment in main's college-admissions sense, for the school
-- orders with an empty seat ranked last, and conversely.
theorem isStableMatching_iff_isStable [Fintype S] {μ : Assignment S C Γ.capacity} :
    Γ.IsStableMatching μ ↔ IsStable Γ.pref (fun c => withSingleLast (Γ.priority c)) μ :=
  ⟨fun ⟨hm, hb⟩ => ⟨fun s => Γ.mem_feasiblePairs_iff_not_lt_none.mp (hm s),
      fun _ _ _ h => h, hb⟩,
    fun ⟨hm, _, hb⟩ => ⟨fun s => Γ.mem_feasiblePairs_iff_not_lt_none.mpr (hm s), hb⟩⟩

/-- **Expanded school-choice instance.** For a school-choice instance
$\Gamma = \langle S, C, \succ, q\rangle$, with students $S$, schools $C$, the students' and the
schools' strict orders $\succ$ and capacities $q$, and an expansion $t$, a natural number $t_c$ of
additional seats at each school $c$, the expanded instance is
$\Gamma_t = \langle S, C, \succ, q + t\rangle$, with capacity $q_c + t_c$ at each school $c$.

Source: introduced here, for the expanded instances of [F. Bobbio, M. Carvalho, A. Lodi, I. Rios and
A. Torrico, *Capacity planning in stable matching* (§3.2, p. 9)][bobbio2024capacity], where the sets
of students and schools are finite and each school ranks only the students who apply to it. -/
def expand (t : C → ℕ) : SchoolChoice S C where
  pref := Γ.pref
  priority := Γ.priority
  capacity := Γ.capacity + t

@[simp]
theorem expand_pref (t : C → ℕ) : (Γ.expand t).pref = Γ.pref :=
  rfl

@[simp]
theorem expand_priority (t : C → ℕ) : (Γ.expand t).priority = Γ.priority :=
  rfl

@[simp]
theorem expand_capacity (t : C → ℕ) (c : C) : (Γ.expand t).capacity c = Γ.capacity c + t c :=
  rfl

@[simp]
theorem rank_expand [Fintype C] (t : C → ℕ) : (Γ.expand t).rank = Γ.rank :=
  rfl

/-- **Total rank of an assignment.** In a school-choice instance with finite sets $S$ of students
and $C$ of schools and a strict preference $\succ_s$ of each student $s$ over
$C \cup \{\varnothing\}$, where $\varnothing$ is being unassigned, let $r_{s,c}$ be the rank of a
school $c$ for $s$, one more than the number of schools that $s$ prefers to $c$, which is the
position of $c$ on $s$'s list when $c$ is on it, and let $r_{s,\varnothing}$ be a real penalty for
leaving $s$ unassigned. The total rank of an assignment $\mu$ of each student $s$ to an element
$\mu(s)$ of $C \cup \{\varnothing\}$ is $\sum_{s \in S} r_{s,\mu(s)}$.

Source: introduced here, for the objective of Problem 1 of [F. Bobbio, M. Carvalho, A. Lodi, I. Rios
and A. Torrico, *Capacity planning in stable matching* (§3.2, p. 9)][bobbio2024capacity], which is
taken there over the stable matchings of the expanded instances only. -/
noncomputable def cost [Fintype S] [Fintype C] (penalty : S → ℝ) (μ : S → Option C) : ℝ :=
  ∑ s, (μ s).elim (penalty s) fun c => (Γ.rank s c : ℝ)

/-- **Feasible solution of the capacity expansion problem.** For a school-choice instance
$\Gamma = \langle S, C, \succ, q\rangle$ with finite sets $S$ of students and $C$ of schools and a
budget $B$, a natural number of additional seats, a feasible solution of the capacity expansion
problem is a pair of an expansion $t$, a natural number $t_c$ of additional seats at each school
$c$, with $\sum_{c \in C} t_c \le B$, and a stable matching $\mu$ of the expanded instance
$\Gamma_t = \langle S, C, \succ, q + t\rangle$: $\mu$ assigns each student $s$ an element $\mu(s)$
of $s$'s list with at most $q_c + t_c$ students at each school $c$, and no student $s$ and school
$c$ have $c \succ_s \mu(s)$ and either fewer than $q_c + t_c$ students at $c$ or $s \succ_c s'$ for
some student $s'$ assigned to $c$.

Source: introduced here, for the constraints of Problem 1 of [F. Bobbio, M. Carvalho, A. Lodi, I.
Rios and A. Torrico, *Capacity planning in stable matching* (§3.2, p. 9)][bobbio2024capacity], where
each school ranks only the students who apply to it. -/
def IsFeasibleExpansion [Fintype S] [Fintype C] (B : ℕ) (t : C → ℕ)
    (μ : Assignment S C (Γ.expand t).capacity) : Prop :=
  ∑ c, t c ≤ B ∧ (Γ.expand t).IsStableMatching μ

/-- **Capacity expansion problem.** For a school-choice instance
$\Gamma = \langle S, C, \succ, q\rangle$ with finite sets $S$ of students and $C$ of schools, a
budget $B$, a natural number of additional seats, and a real penalty $r_{s,\varnothing}$ for leaving
each student $s$ unassigned, the capacity expansion problem asks to minimize the total rank
$\sum_{s \in S} r_{s,\mu(s)}$, where $r_{s,c}$ is the position of a school $c$ on $s$'s list, over
the pairs of an expansion $t$, natural numbers $t_c$ of additional seats at the schools $c$ with
$\sum_{c \in C} t_c \le B$, and a stable matching $\mu$ of the expanded instance
$\Gamma_t = \langle S, C, \succ, q + t\rangle$. A pair $(t, \mu)$ is an optimal solution if it is
such a feasible pair and its total rank is at most that of every feasible pair.

Source: introduced here, for Problem 1 of [F. Bobbio, M. Carvalho, A. Lodi, I. Rios and A. Torrico,
*Capacity planning in stable matching* (§3.2, p. 9)][bobbio2024capacity], where each school ranks
only the students who apply to it. -/
def IsOptimalExpansion [Fintype S] [Fintype C] (B : ℕ) (penalty : S → ℝ) (t : C → ℕ)
    (μ : Assignment S C (Γ.expand t).capacity) : Prop :=
  Γ.IsFeasibleExpansion B t μ ∧ ∀ (t' : C → ℕ) (μ' : Assignment S C (Γ.expand t').capacity),
    Γ.IsFeasibleExpansion B t' μ' → Γ.cost penalty μ.assign ≤ Γ.cost penalty μ'.assign

/-- **Existence of an optimal capacity expansion.** For every school-choice instance with finite
sets of students and schools, every budget $B$ of additional seats and all real penalties for
leaving students unassigned, the capacity expansion problem has an optimal solution: an expansion
$t$, natural numbers $t_c$ of additional seats with $\sum_c t_c \le B$, and a stable matching of the
expanded instance $\Gamma_t$ whose total rank is at most that of every such pair.

Source: [F. Bobbio, M. Carvalho, A. Lodi, I. Rios and A. Torrico, *Capacity planning in stable
matching* (§3.2, p. 9)][bobbio2024capacity], which notes that an optimal solution always exists, the
original capacities with the matching of the student-proposing deferred acceptance algorithm being
feasible; that the minimum is attained, over the finitely many assignments of the feasible pairs, is
derived here. -/
theorem exists_isOptimalExpansion [Fintype S] [Fintype C] (B : ℕ) (penalty : S → ℝ) :
    ∃ (t : C → ℕ) (μ : Assignment S C (Γ.expand t).capacity),
      Γ.IsOptimalExpansion B penalty t μ := by
  classical
  obtain ⟨a₀, ha₀, -⟩ := exists_studentOptimal_stable (Γ.expand 0).capacity Γ.pref
    (fun c => withSingleLast (Γ.priority c))
  have hfeas₀ : Γ.IsFeasibleExpansion B 0 a₀ :=
    ⟨by simp, (Γ.expand 0).isStableMatching_iff_isStable.mpr ha₀⟩
  let F : Finset (S → Option C) := Finset.univ.filter fun f =>
    ∃ (t : C → ℕ) (μ : Assignment S C (Γ.expand t).capacity),
      Γ.IsFeasibleExpansion B t μ ∧ μ.assign = f
  have hF : F.Nonempty :=
    ⟨a₀.assign, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, a₀, hfeas₀, rfl⟩⟩
  obtain ⟨f, hf, hmin⟩ := F.exists_min_image (Γ.cost penalty) hF
  obtain ⟨t, μ, hμ, rfl⟩ := (Finset.mem_filter.mp hf).2
  exact ⟨t, μ, hμ, fun t' μ' h' =>
    hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t', μ', h', rfl⟩)⟩

end SchoolChoice

end MathlibExt.GameTheory.Matching.CapacityExpansion
