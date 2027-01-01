/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Random assignment with quotas, weak invariance and truncations

Agents with strict preferences over object types, each type with a supply of identical copies,
receive random allocations, one unit each. A random assignment is compared by stochastic
dominance through the surpluses `F(≻_i, a, P_i)`, the probabilities of objects at least as good
as `a`. A mechanism is weakly invariant if an agent's probability of an object depends only on its
ranking down to that object. With a null object `∅`, standing for being unassigned, a truncation
shortens the list of acceptable objects from below, and a mechanism is weakly truncation robust
if a truncation that keeps an object acceptable does not change the probability of that object.
Hashimoto, Hirata, Kesten, Kurino and Ünver show that weak invariance implies weak truncation
robustness, and that the converse holds for individually rational mechanisms.

## Main definitions

* `Supply`: the supplies of the object types.
* `IsRandomAssignment`, `IsMechanism`: random assignments and mechanisms.
* `upperContour`, `surplus`, `StochDominates`: upper contour sets, surpluses and stochastic
  dominance.
* `IsSDEfficient`, `IsNonWasteful`, `IsSDEnvyFree`, `IsOrdinallyFair`: properties of random
  assignments at a profile.
* `IsWeaklyInvariant`: weak invariance of a mechanism.
* `IsTruncation`, `IsWeaklyTruncationRobust`, `IsIndividuallyRational`: truncations, weak
  truncation robustness and individual rationality, for a null object.

## Main results

* `isWeaklyTruncationRobust_of_isWeaklyInvariant_and_converse`: weak invariance implies weak
  truncation robustness, and the converse holds for individually rational mechanisms.

## Implementation notes

A preference is main's `StrictTotalOrder`, with `r.lt b a` meaning that `b` is preferred to `a`;
a profile is a map from agents to preferences, and a mechanism a map from profiles to matrices.
The null object is any object `null`; its supply plays no role in these results.

The source also says that a mechanism satisfies a property of random assignments if its outcome has
it at every profile, and that a random assignment stochastically dominates another at a profile if
each agent's random allocation does at that agent's preference. No declaration here states these
two conventions; `IsSDEfficient` spells out the second.

For the converse, at an acceptable object `a` the truncation `cutBelow r a null` keeps exactly the
objects at least as good as `a` acceptable, and it is a truncation of every preference with the
same ranking down to `a`. At the null object, the agent's probabilities of the acceptable objects
do not change, and individual rationality and the unit row sum give the probability of `∅`.

The source defines a truncation by the first two conditions of `IsTruncation`, citing Roth and
Rothblum. Its proof of the first part uses that a truncation keeps the ranking down to every object
that stays acceptable, which needs the third condition, that the objects that stay acceptable are
ranked above those that are dropped. The page includes it, and so does `IsTruncation`.

Public helpers: `mem_upperContour`, `upperContour_eq_of_isTruncation`, `cutLevel`, `cutBelow`,
`lt_null_cutBelow`, `isTruncation_cutBelow`, `acceptableSet`, `mem_acceptableSet`,
`add_sum_acceptableSet`, `isWeaklyTruncationRobust_of_isWeaklyInvariant` and
`isWeaklyInvariant_of_isWeaklyTruncationRobust`.

## References

* T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches to the
  probabilistic serial mechanism*, Theoretical Economics 9 (2014), 253–277.
-/

@[expose] public section

open Finset Function MathlibExt.Order

namespace MathlibExt.GameTheory.Matching.RandomAssignment

/-- **Supplies of object types.** For a finite set `N` of agents and a finite set `A` of object
types, the supply (quota) `q_a` of each type `a`, a positive integer counting identical copies,
with `∑_a q_a ≥ |N|`.

Source: T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches
to the probabilistic serial mechanism", *Theoretical Economics* 9 (2014), 253–277, Section 2,
which gives each type `a` a quota `q_a` of identical copies with `∑_a q_a ≥ |N|`, and does not
require `q_a > 0`. -/
structure Supply (N A : Type*) [Fintype N] [Fintype A] where
  /-- The supply of each object type. -/
  quota : A → ℕ
  quota_pos : ∀ a, 0 < quota a
  card_le_sum : Fintype.card N ≤ ∑ a, quota a

variable {N A : Type*} [Fintype N] [Fintype A]

/-- **Random assignment.** Fix a finite set `N` of agents and a finite set `A` of object types
with supplies `q_a`. A real matrix `P = [p_{i,a}]` indexed by `i ∈ N` and `a ∈ A` is a random
assignment if every entry lies in `[0, 1]`, `∑_i p_{i,a} ≤ q_a` for each type `a` and
`∑_a p_{i,a} = 1` for each agent `i`. Row `P_i` is the random allocation of agent `i`.

Source: T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches
to the probabilistic serial mechanism", *Theoretical Economics* 9 (2014), 253–277, Section 2. -/
def IsRandomAssignment (S : Supply N A) (P : N → A → ℝ) : Prop :=
  (∀ i a, 0 ≤ P i a ∧ P i a ≤ 1) ∧ (∀ a, ∑ i, P i a ≤ S.quota a) ∧ ∀ i, ∑ a, P i a = 1

/-- **Mechanism.** Fix a finite set `N` of agents and a finite set `A` of object types with
supplies `q_a`. A map `φ` from profiles `≻ = (≻_i)_{i ∈ N}` of strict preferences over `A` to
real matrices indexed by `N × A` is a mechanism if `φ(≻)` is a random assignment for these
supplies at every profile `≻`.

Source: T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches
to the probabilistic serial mechanism", *Theoretical Economics* 9 (2014), 253–277, Section 2. -/
def IsMechanism (S : Supply N A) (φ : (N → StrictTotalOrder A) → N → A → ℝ) : Prop :=
  ∀ pr, IsRandomAssignment S (φ pr)

omit [Fintype N] in
/-- **Upper contour set.** Let `≻` be a strict preference on a finite set `A` of object types.
For `a ∈ A`, the upper contour set `U(≻, a)` consists of all `b ∈ A` with `b ⪰ a`, that is,
`b = a` or `b ≻ a`.

Source: T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches
to the probabilistic serial mechanism", *Theoretical Economics* 9 (2014), 253–277, Section 2. -/
noncomputable def upperContour (r : StrictTotalOrder A) (a : A) : Finset A := by
  classical exact univ.filter fun b => b = a ∨ r.lt b a

omit [Fintype N] in
/-- **Surplus.** Let `≻` be a strict preference on a finite set `A` of object types. For any
real vector `p` indexed by `A` and any `a ∈ A`, the surplus is `F(≻, a, p) = ∑_{b ∈ U(≻, a)} p_b`,
where `U(≻, a)` contains exactly the types at least as good as `a`. When `p` is a random allocation
(nonnegative entries summing to one), this sum is the probability of receiving a type at least
as good as `a`.

Source: [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches
to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277
(Section 2)][hashimoto2014two] for random allocations.
The formula here applies to arbitrary real vectors. -/
noncomputable def surplus (r : StrictTotalOrder A) (a : A) (p : A → ℝ) : ℝ :=
  ∑ b ∈ upperContour r a, p b

omit [Fintype N] in
/-- **Stochastic dominance.** Let `≻` be a strict preference on a finite set `A` of object
types. For arbitrary real vectors `p` and `p'` indexed by `A`, `p` stochastically dominates `p'`
at `≻` if their surpluses satisfy `F(≻, a, p) ≥ F(≻, a, p')` for every `a ∈ A`. For random
allocations this compares the probabilities of receiving a type at least as good as each cutoff.

Source: [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches
to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277
(Section 2)][hashimoto2014two] for random allocations.
The comparison here requires neither nonnegativity nor unit sums. -/
def StochDominates (r : StrictTotalOrder A) (p p' : A → ℝ) : Prop :=
  ∀ a, surplus r a p' ≤ surplus r a p

/-- **Sd-efficiency.** Fix supplies for finite sets of agents and object types and a profile
`≻` of strict preferences. An arbitrary real matrix `P` with agents as rows and types as columns
passes the sd-efficiency test if there is no random assignment `R ≠ P` for these supplies such
that, for every agent `i`, row `R_i` stochastically dominates row `P_i` at `≻_i`. Only the
alternative `R` must be feasible; the test does not require `P` to be a random assignment.

Source: [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches
to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277
(Section 2)][hashimoto2014two] for random assignments.
The test here extends to arbitrary `P`. -/
def IsSDEfficient (S : Supply N A) (pr : N → StrictTotalOrder A) (P : N → A → ℝ) : Prop :=
  ∀ R, IsRandomAssignment S R → R ≠ P → ¬ ∀ i, StochDominates (pr i) (R i) (P i)

/-- **Non-wastefulness.** Fix finite sets of agents and object types, supplies `q_b` of the
types and a profile `≻` of strict preferences. For any real matrix `P = [p_{i,a}]` indexed by
agents and types, the non-wastefulness condition is that whenever `p_{i,a} > 0`, every type `b`
that agent `i` prefers to `a` has column sum `∑_j p_{j,b} = q_b`. The matrix need not be a
random assignment.

Source: [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches
to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277
(Section 2)][hashimoto2014two] for random assignments.
The condition here extends to arbitrary real matrices. -/
def IsNonWasteful (S : Supply N A) (pr : N → StrictTotalOrder A) (P : N → A → ℝ) : Prop :=
  ∀ i a, 0 < P i a → ∀ b, (pr i).lt b a → ∑ j, P j b = S.quota b

omit [Fintype N] in
/-- **Sd-envy-freeness.** Fix a profile `≻` of strict preferences over a finite set of object
types. For any real matrix `P` with agents as rows and types as columns, the sd-envy-freeness
condition is that for every pair of agents `i` and `j`, row `P_i` stochastically dominates row
`P_j` at `≻_i`. The rows need not be random allocations.

Source: [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches
to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277
(Section 2)][hashimoto2014two] for random assignments.
The condition here extends to arbitrary real matrices. -/
def IsSDEnvyFree (pr : N → StrictTotalOrder A) (P : N → A → ℝ) : Prop :=
  ∀ i j, StochDominates (pr i) (P i) (P j)

omit [Fintype N] in
/-- **Ordinal fairness.** Fix a profile `≻` of strict preferences over a finite set of object
types. For any real matrix `P = [p_{i,a}]` with agents as rows and types as columns, ordinal
fairness requires that for every type `a` and all agents `i` and `j`, if `p_{i,a} > 0` then
the row surpluses satisfy `F(≻_i, a, P_i) ≤ F(≻_j, a, P_j)`. No feasibility condition is imposed
on `P`.

Source: [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches
to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277
(Section 3, Definition 1)][hashimoto2014two] for random
assignments. The condition here extends to arbitrary real matrices. -/
def IsOrdinallyFair (pr : N → StrictTotalOrder A) (P : N → A → ℝ) : Prop :=
  ∀ a i j, 0 < P i a → surplus (pr i) a (P i) ≤ surplus (pr j) a (P j)

variable [DecidableEq N]

omit [Fintype N] in
/-- **Weak invariance.** Let `φ` be any map from profiles of strict preferences over a finite
set of object types to real matrices indexed by agents and types. Its values need not be random
assignments. For each profile `≻`, agent `i`, type `a` and alternative strict preference `≻'_i`,
suppose the upper contour sets `U(≻'_i, a)` and `U(≻_i, a)` coincide and the two preferences
induce the same order on that set. Weak invariance means that replacing only `i`'s preference
leaves the entry for `i` and `a` unchanged: `φ_{i,a}(≻) = φ_{i,a}(≻'_i, ≻_{-i})`. The profile
update uses decidable equality of agents.

Source: [T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, *Two axiomatic approaches
to the probabilistic serial mechanism*, *Theoretical Economics* 9 (2014), 253–277
(Section 3, Definition 2)][hashimoto2014two] for mechanisms.
The condition here extends to arbitrary matrix-valued maps on profiles. -/
def IsWeaklyInvariant (φ : (N → StrictTotalOrder A) → N → A → ℝ) : Prop :=
  ∀ (pr : N → StrictTotalOrder A) (i : N) (a : A) (r : StrictTotalOrder A),
    upperContour r a = upperContour (pr i) a →
    (∀ b ∈ upperContour (pr i) a, ∀ c ∈ upperContour (pr i) a, r.lt b c ↔ (pr i).lt b c) →
    φ (update pr i r) i a = φ pr i a

omit [Fintype N] [DecidableEq N] in
/-- **Truncation.** For a null object `∅`, standing for remaining unassigned, an object type `a`
is acceptable at a strict preference `≻` if `a ≻ ∅`. A strict preference `≻'` is a truncation of
`≻` if `U(≻', ∅) ⊆ U(≻, ∅)`, `≻` and `≻'` induce the same order on `U(≻', ∅)`, and every type
acceptable at `≻'` is ranked by `≻` above every type acceptable at `≻` but not at `≻'`: it drops
a tail of the list of acceptable types and keeps the order of those that remain.

Source: introduced here, for the truncations of T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and
M. U. Ünver, "Two axiomatic approaches to the probabilistic serial mechanism", *Theoretical
Economics* 9 (2014), 253–277, Section 6, which is stated there by the first two conditions. -/
def IsTruncation (null : A) (r r' : StrictTotalOrder A) : Prop :=
  upperContour r' null ⊆ upperContour r null ∧
    (∀ b ∈ upperContour r' null, ∀ c ∈ upperContour r' null, r'.lt b c ↔ r.lt b c) ∧
    ∀ b c, r'.lt b null → r.lt c null → ¬ r'.lt c null → r.lt b c

omit [Fintype N] in
/-- **Weak truncation robustness.** For a null object `∅`, a mechanism `φ` is weakly truncation
robust if `φ_{i,a}(≻) = φ_{i,a}(≻'_i, ≻_{-i})` for every profile `≻`, agent `i` and object type
`a`, whenever `≻'_i` is a truncation of `≻_i` with `a ≻'_i ∅`.

Source: introduced here, for the weak truncation robustness of T. Hashimoto, D. Hirata, O. Kesten,
M. Kurino and M. U. Ünver, "Two axiomatic approaches to the probabilistic serial mechanism",
*Theoretical Economics* 9 (2014), 253–277, Section 6, Definition 3, which is stated there for
truncations defined by `U(≻', ∅) ⊆ U(≻, ∅)` and the same order on `U(≻', ∅)` alone. -/
def IsWeaklyTruncationRobust (null : A) (φ : (N → StrictTotalOrder A) → N → A → ℝ) : Prop :=
  ∀ (pr : N → StrictTotalOrder A) (i : N) (a : A) (r : StrictTotalOrder A),
    IsTruncation null (pr i) r → r.lt a null → φ (update pr i r) i a = φ pr i a

omit [Fintype N] [DecidableEq N] in
/-- **Individual rationality.** For a null object `∅`, a mechanism `φ` is individually rational
if `φ_{i,a}(≻) = 0` for every profile `≻`, agent `i` and object type `a` with `∅ ≻_i a`.

Source: T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches
to the probabilistic serial mechanism", *Theoretical Economics* 9 (2014), 253–277, Section 6,
Definition 4. -/
def IsIndividuallyRational (null : A) (φ : (N → StrictTotalOrder A) → N → A → ℝ) : Prop :=
  ∀ (pr : N → StrictTotalOrder A) (i : N) (a : A), (pr i).lt null a → φ pr i a = 0

/-! #### Helpers -/

section Preferences

variable {r r' : StrictTotalOrder A} {a b null : A}

omit [Fintype N] [DecidableEq N] in
-- Membership in an upper contour set.
theorem mem_upperContour : b ∈ upperContour r a ↔ b = a ∨ r.lt b a := by
  classical
  simp [upperContour]

omit [Fintype N] [DecidableEq N] in
-- Under a truncation, an object that stays acceptable has the same upper contour set, with the
-- same order on it.
theorem upperContour_eq_of_isTruncation (h : IsTruncation null r r') (ha : r'.lt a null) :
    upperContour r' a = upperContour r a ∧
      ∀ b ∈ upperContour r a, ∀ c ∈ upperContour r a, r'.lt b c ↔ r.lt b c := by
  obtain ⟨hsub, hord, htail⟩ := h
  have hmem' : ∀ {x}, r'.lt x null → x ∈ upperContour r' null :=
    fun hx => mem_upperContour.2 (Or.inr hx)
  have ha' := hmem' ha
  have har : r.lt a null := by
    rcases mem_upperContour.1 (hsub ha') with h0 | h0
    · exact absurd (h0 ▸ ha) (r'.irrefl _)
    · exact h0
  -- Every object at least as good as `a` at `≻` stays acceptable at `≻'`.
  have hkeep : ∀ x ∈ upperContour r a, x ∈ upperContour r' null := by
    intro x hx
    rcases mem_upperContour.1 hx with hxa | hxa
    · exact hxa ▸ ha'
    · by_contra hn
      have hxn : r.lt x null := r.trans hxa har
      have hne : ¬ r'.lt x null := fun h' => hn (hmem' h')
      exact asymm (htail a x ha hxn hne) hxa
  have heq : upperContour r' a = upperContour r a := by
    ext x
    constructor
    · intro hx
      rcases mem_upperContour.1 hx with hxa | hxa
      · exact mem_upperContour.2 (Or.inl hxa)
      · have hx' := hmem' (r'.trans hxa ha)
        exact mem_upperContour.2 (Or.inr ((hord x hx' a ha').1 hxa))
    · intro hx
      rcases mem_upperContour.1 hx with hxa | hxa
      · exact mem_upperContour.2 (Or.inl hxa)
      · exact mem_upperContour.2 (Or.inr ((hord x (hkeep x hx) a ha').2 hxa))
  exact ⟨heq, fun b hb c hc => hord b (hkeep b hb) c (hkeep c hc)⟩

omit [Fintype A] [Fintype N] [DecidableEq N] in
-- Objects at least as good as the cutoff have level 0. Of the remaining objects,
-- the null object has level 1 and all others have level 2.
noncomputable def cutLevel (r : StrictTotalOrder A) (a null x : A) : ℕ := by
  classical exact if x = a ∨ r.lt x a then 0 else if x = null then 1 else 2

omit [Fintype A] [Fintype N] [DecidableEq N] in
private theorem cutLevel_of_mem {x : A} (h : x = a ∨ r.lt x a) : cutLevel r a null x = 0 := by
  classical
  simp [cutLevel, h]

omit [Fintype A] [Fintype N] [DecidableEq N] in
private theorem cutLevel_null (hn : ¬ (null = a ∨ r.lt null a)) : cutLevel r a null null = 1 := by
  classical
  simp [cutLevel, hn]

omit [Fintype A] [Fintype N] [DecidableEq N] in
private theorem one_le_cutLevel {x : A} (h : ¬ (x = a ∨ r.lt x a)) : 1 ≤ cutLevel r a null x := by
  classical
  unfold cutLevel
  split_ifs <;> omega

omit [Fintype A] [Fintype N] [DecidableEq N] in
private theorem cutLevel_eq_one {x : A} (h : cutLevel r a null x = 1) : x = null := by
  classical
  unfold cutLevel at h
  split_ifs at h with h1 h2 <;> first | exact h2 | omega

omit [Fintype A] [Fintype N] [DecidableEq N] in
-- Order by cut level, breaking ties by the original preference. When the cutoff
-- is strictly preferred to the null object, exactly the objects at least as good
-- as the cutoff remain acceptable.
noncomputable def cutBelow (r : StrictTotalOrder A) (a null : A) : StrictTotalOrder A where
  lt x y := cutLevel r a null x < cutLevel r a null y ∨
    (cutLevel r a null x = cutLevel r a null y ∧ r.lt x y)
  irrefl x h := by
    rcases h with h | h
    · exact lt_irrefl _ h
    · exact r.irrefl x h.2
  trans {x y z} hxy hyz := by
    rcases hxy with h1 | ⟨h1, h1'⟩ <;> rcases hyz with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, r.trans h1' h2'⟩
  total {x y} hne := by
    rcases lt_trichotomy (cutLevel r a null x) (cutLevel r a null y) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases r.total hne with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inr (Or.inl h)

omit [Fintype A] [Fintype N] [DecidableEq N] in
private theorem not_null_mem (har : r.lt a null) : ¬ (null = a ∨ r.lt null a) := by
  rintro (h | h)
  · exact r.irrefl a (h ▸ har)
  · exact asymm har h

omit [Fintype A] [Fintype N] [DecidableEq N] in
-- In `cutBelow r a null`, an object is preferred to `∅` exactly when it is at least as good as `a`.
private theorem cutBelow_lt_null_iff (har : r.lt a null) {x : A} :
    (cutBelow r a null).lt x null ↔ x = a ∨ r.lt x a := by
  have hn := not_null_mem har
  change cutLevel r a null x < cutLevel r a null null ∨
    (cutLevel r a null x = cutLevel r a null null ∧ r.lt x null) ↔ _
  rw [cutLevel_null hn]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · by_contra hx
      have := one_le_cutLevel (null := null) hx
      omega
    · exact absurd (cutLevel_eq_one h ▸ h') (r.irrefl _)
  · intro h
    exact Or.inl (by rw [cutLevel_of_mem h]; omega)

omit [Fintype A] [Fintype N] [DecidableEq N] in
-- On the objects at least as good as `a`, `cutBelow r a null` is the order of `≻`.
private theorem cutBelow_lt_iff_of_mem {x y : A} (hx : x = a ∨ r.lt x a) (hy : y = a ∨ r.lt y a) :
    (cutBelow r a null).lt x y ↔ r.lt x y := by
  change cutLevel r a null x < cutLevel r a null y ∨
    (cutLevel r a null x = cutLevel r a null y ∧ r.lt x y) ↔ _
  rw [cutLevel_of_mem hx, cutLevel_of_mem hy]
  simp

omit [Fintype A] [Fintype N] [DecidableEq N] in
-- An acceptable object stays acceptable when it is cut below.
theorem lt_null_cutBelow (har : r.lt a null) : (cutBelow r a null).lt a null :=
  (cutBelow_lt_null_iff har).2 (Or.inl rfl)

omit [Fintype N] [DecidableEq N] in
-- `cutBelow r a null` is a truncation of every preference `≻'` with `U(≻', a) = U(≻, a)` and the
-- same order on it, for an acceptable object `a`; in particular of `≻`.
theorem isTruncation_cutBelow (har : r.lt a null) (hU : upperContour r' a = upperContour r a)
    (hord : ∀ b ∈ upperContour r a, ∀ c ∈ upperContour r a, r'.lt b c ↔ r.lt b c) :
    IsTruncation null r' (cutBelow r a null) := by
  have hn := not_null_mem har
  have hU' : ∀ {x}, x ∈ upperContour r a ↔ x ∈ upperContour r' a := by
    intro x
    rw [hU]
  -- `a` is acceptable at `≻'` too.
  have har' : r'.lt a null := by
    have hnot : null ∉ upperContour r' a := by
      rw [hU, mem_upperContour]
      exact hn
    refine ((trichotomous_of _ _ _).resolve_left
      (fun h => hnot (mem_upperContour.2 (Or.inr h)))).resolve_left ?_
    exact fun h => hn (Or.inl h)
  have hgood : ∀ {x}, x ∈ upperContour r a → r'.lt x null := by
    intro x hx
    rcases mem_upperContour.1 (hU'.1 hx) with hxa | hxa
    · exact hxa ▸ har'
    · exact r'.trans hxa har'
  -- The acceptable objects of the cut, and `∅`.
  have hmemt : ∀ {x}, x ∈ upperContour (cutBelow r a null) null ↔
      x = null ∨ x ∈ upperContour r a := by
    intro x
    rw [mem_upperContour, cutBelow_lt_null_iff har, mem_upperContour]
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_, fun x y hx hy hny => ?_⟩
  · rcases hmemt.1 hx with hxn | hx
    · exact mem_upperContour.2 (Or.inl hxn)
    · exact mem_upperContour.2 (Or.inr (hgood hx))
  · rcases hmemt.1 hx with hxn | hx <;> rcases hmemt.1 hy with hyn | hy
    · rw [hxn, hyn]
      exact ⟨fun h => absurd h ((cutBelow r a null).irrefl _), fun h => absurd h (r'.irrefl _)⟩
    · rw [hxn]
      exact ⟨fun h => absurd ((cutBelow_lt_null_iff har).2 (mem_upperContour.1 hy)) (asymm h),
        fun h => absurd (hgood hy) (asymm h)⟩
    · rw [hyn]
      exact ⟨fun _ => hgood hx, fun _ => (cutBelow_lt_null_iff har).2 (mem_upperContour.1 hx)⟩
    · rw [cutBelow_lt_iff_of_mem (mem_upperContour.1 hx) (mem_upperContour.1 hy), hord x hx y hy]
  · -- `y` is acceptable at `≻'` but not at the cut, so it is worse than `a` at `≻'`.
    have hxa := (cutBelow_lt_null_iff har).1 hx
    have hya : ¬ (y = a ∨ r.lt y a) := fun h => hny ((cutBelow_lt_null_iff har).2 h)
    have hy' : y ∉ upperContour r' a := fun h => hya (mem_upperContour.1 (hU'.2 h))
    have hay : r'.lt a y := by
      refine ((trichotomous_of _ _ _).resolve_left
        (fun h => hy' (mem_upperContour.2 (Or.inr h)))).resolve_left ?_
      exact fun h => hya (Or.inl h)
    rcases mem_upperContour.1 (hU'.1 (mem_upperContour.2 hxa)) with hxa' | hxa'
    · exact hxa' ▸ hay
    · exact r'.trans hxa' hay

end Preferences

omit [Fintype N] [DecidableEq N] in
-- The objects acceptable at a preference: those preferred to `∅`.
noncomputable def acceptableSet (r : StrictTotalOrder A) (null : A) : Finset A := by
  classical exact univ.filter fun b => r.lt b null

omit [Fintype N] [DecidableEq N] in
-- Membership in the set of acceptable objects.
theorem mem_acceptableSet {r : StrictTotalOrder A} {null b : A} :
    b ∈ acceptableSet r null ↔ r.lt b null := by
  classical
  simp [acceptableSet]

omit [DecidableEq N] in
-- With individual rationality, an agent's probability of `∅` and of the acceptable objects sum to
-- one.
theorem add_sum_acceptableSet {S : Supply N A} {φ : (N → StrictTotalOrder A) → N → A → ℝ}
    {null : A} (hφ : IsMechanism S φ) (hIR : IsIndividuallyRational null φ)
    (pr : N → StrictTotalOrder A) (i : N) :
    φ pr i null + ∑ b ∈ acceptableSet (pr i) null, φ pr i b = 1 := by
  classical
  rw [← (hφ pr).2.2 i, ← Finset.add_sum_erase _ _ (mem_univ null)]
  congr 1
  refine Finset.sum_subset (fun b hb => ?_) (fun b hb hbn => ?_)
  · have hlt := mem_acceptableSet.1 hb
    exact mem_erase.2 ⟨fun h => (pr i).irrefl _ (h ▸ hlt), mem_univ _⟩
  · have hne : b ≠ null := (mem_erase.1 hb).1
    have hnlt : ¬ (pr i).lt b null := fun h => hbn (mem_acceptableSet.2 h)
    exact hIR pr i b (((trichotomous_of _ _ _).resolve_left hnlt).resolve_left hne)

omit [Fintype N] in
-- Weak invariance implies weak truncation robustness.
theorem isWeaklyTruncationRobust_of_isWeaklyInvariant {φ : (N → StrictTotalOrder A) → N → A → ℝ}
    {null : A} (h : IsWeaklyInvariant φ) : IsWeaklyTruncationRobust null φ := by
  intro pr i a r ht ha
  obtain ⟨hU, hord⟩ := upperContour_eq_of_isTruncation ht ha
  exact h pr i a r hU hord

-- For a mechanism, individual rationality and weak truncation robustness imply weak invariance.
theorem isWeaklyInvariant_of_isWeaklyTruncationRobust {S : Supply N A}
    {φ : (N → StrictTotalOrder A) → N → A → ℝ} {null : A} (hφ : IsMechanism S φ)
    (hIR : IsIndividuallyRational null φ) (hT : IsWeaklyTruncationRobust null φ) :
    IsWeaklyInvariant φ := by
  intro pr i a r' hU hord
  have hupd : update pr i r' i = r' := update_self i r' pr
  by_cases han : a = null
  · -- At the null object: `≻'` is a truncation of `≻` with the same acceptable objects.
    subst han
    have hacc : ∀ {b}, r'.lt b a ↔ (pr i).lt b a := by
      intro b
      by_cases hb : b = a
      · rw [hb]
        exact ⟨fun h => absurd h (r'.irrefl _), fun h => absurd h ((pr i).irrefl _)⟩
      · have h1 : b ∈ upperContour r' a ↔ b ∈ upperContour (pr i) a := by rw [hU]
        simpa [mem_upperContour, hb] using h1
    have htr : IsTruncation a (pr i) r' := by
      refine ⟨hU.le, fun b hb c hc => hord b (hU ▸ hb) c (hU ▸ hc), fun b c _ hc hc' => ?_⟩
      exact absurd (hacc.2 hc) hc'
    have h1 := add_sum_acceptableSet hφ hIR pr i
    have h2 := add_sum_acceptableSet hφ hIR (update pr i r') i
    have hset : acceptableSet (update pr i r' i) a = acceptableSet (pr i) a := by
      ext b
      rw [hupd, mem_acceptableSet, mem_acceptableSet, hacc]
    rw [hset] at h2
    have hsum : ∑ b ∈ acceptableSet (pr i) a, φ (update pr i r') i b =
        ∑ b ∈ acceptableSet (pr i) a, φ pr i b :=
      Finset.sum_congr rfl fun b hb => hT pr i b r' htr (hacc.2 (mem_acceptableSet.1 hb))
    linarith
  · by_cases hacc : (pr i).lt a null
    · -- An acceptable object: cut both preferences below `a`.
      have h1 := hT pr i a (cutBelow (pr i) a null)
        (isTruncation_cutBelow hacc rfl fun _ _ _ _ => Iff.rfl) (lt_null_cutBelow hacc)
      have h2 := hT (update pr i r') i a (cutBelow (pr i) a null)
        (by rw [hupd]; exact isTruncation_cutBelow hacc hU hord) (lt_null_cutBelow hacc)
      rw [update_idem] at h2
      rw [← h2, h1]
    · -- An unacceptable object: both probabilities vanish.
      have hlt : (pr i).lt null a := ((trichotomous_of _ _ _).resolve_left hacc).resolve_left han
      have hlt' : r'.lt null a := by
        have hmem : null ∈ upperContour r' a := by
          rw [hU, mem_upperContour]
          exact Or.inr hlt
        rcases mem_upperContour.1 hmem with h | h
        · exact absurd h.symm han
        · exact h
      rw [hIR pr i a hlt, hIR (update pr i r') i a (by rw [hupd]; exact hlt')]

/-! #### Result -/

/-- **Weak invariance and weak truncation robustness.** For supplies of the object types and a
null object `∅`, every weakly invariant mechanism is weakly truncation robust, and every
individually rational, weakly truncation robust mechanism is weakly invariant.

Source's version: the source takes the supply of `∅` to be at least the number of agents, which
is not used here, and a truncation by its first two conditions; its proof of the first part uses
that a truncation keeps the ranking down to every object that stays acceptable, which needs the
third.

Source: T. Hashimoto, D. Hirata, O. Kesten, M. Kurino and M. U. Ünver, "Two axiomatic approaches
to the probabilistic serial mechanism", *Theoretical Economics* 9 (2014), 253–277, Section 6,
Proposition 1 and its proof. -/
theorem isWeaklyTruncationRobust_of_isWeaklyInvariant_and_converse
    {S : Supply N A} {φ : (N → StrictTotalOrder A) → N → A → ℝ} (hφ : IsMechanism S φ)
    (null : A) :
    (IsWeaklyInvariant φ → IsWeaklyTruncationRobust null φ) ∧
      (IsIndividuallyRational null φ → IsWeaklyTruncationRobust null φ →
        IsWeaklyInvariant φ) :=
  ⟨isWeaklyTruncationRobust_of_isWeaklyInvariant,
    isWeaklyInvariant_of_isWeaklyTruncationRobust hφ⟩

end MathlibExt.GameTheory.Matching.RandomAssignment
