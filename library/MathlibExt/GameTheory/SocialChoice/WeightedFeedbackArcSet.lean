/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.VotingRules
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted feedback arc set on tournaments

Kenyon-Mathieu and Schudy's weighted feedback arc set problem on tournaments: given nonnegative
weights `w x y` on the ordered pairs of distinct vertices with `b ≤ w x y + w y x ≤ 1`, find a
strict total order of the vertices of minimum cost, the total weight of the ordered pairs that the
order places the other way round. This module defines

* the instances (`WeightedFASInstance`), the cost of an order (`WeightedFASInstance.cost`) and the
  optimal orders (`WeightedFASInstance.IsOptimal`);
* the unweighted instance of a tournament (`WeightedFASInstance.ofTournament`);
* the Kemeny–Young instance of a list of rankings (`WeightedFASInstance.kemenyYoung`), whose weight
  `w x y` is the fraction of the rankings that place `x` before `y`;

and proves that the cost of an order for a Kemeny–Young instance is its Kemeny score divided by the
number of rankings, its average number of pairwise disagreements with the rankings
(`WeightedFASInstance.kemenyYoung_cost`).

## Conventions

The source fixes a constant `b ∈ (0, 1]` and a finite set of vertices. Here `b` is any real number,
the instances are defined for every type of vertices, finite where a cost is taken, and the weights
`w x x` are unconstrained. Orders and rankings are the strict total orders
`MathlibExt.Order.StrictTotalOrder`, as for the rankings of
`MathlibExt.GameTheory.SocialChoice.VotingRules`, whose Kendall tau distance `kendallTau` and Kemeny
score `kemenyScore` state `kemenyYoung_cost`; `kemenyYoung_isOptimal_iff` identifies the optimal
orders of a Kemeny–Young instance with the Kemeny rankings `IsKemenyRanking` of that module. The
polynomial-time approximation scheme of the source (Theorem 1) is not stated here.

## References

* C. Kenyon-Mathieu and W. Schudy, *How to rank with few errors: a PTAS for weighted feedback arc
  set on tournaments*, Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC
  2007), ACM, 2007, https://doi.org/10.1145/1250790.1250806; the camera-ready version was read.
  Section 1: Problem 1 and the description of Kemeny–Young rank aggregation.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.WeightedFeedbackArcSet

open MathlibExt.Order Finset

/-- **Instances of weighted feedback arc set on tournaments.** For a set `V` of vertices and a real
number `b`, an instance consists of real weights `w x y`, one for each ordered pair of vertices,
with `w x y ≥ 0` and `b ≤ w x y + w y x ≤ 1` for all distinct vertices `x` and `y`; the weights
`w x x` are unconstrained.

Source: introduced here, for the instances of Weighted FAS Tournament of Kenyon-Mathieu and Schudy
(STOC 2007, ACM, https://doi.org/10.1145/1250790.1250806, Section 1, Problem 1; the camera-ready
version (the version read)), which are stated there for a finite set of vertices and a fixed
constant `b ∈ (0, 1]`. -/
structure WeightedFASInstance (V : Type*) (b : ℝ) where
  /-- The weight of the ordered pair `(x, y)`. -/
  w : V → V → ℝ
  /-- The weights of the ordered pairs of distinct vertices are nonnegative. -/
  nonneg : ∀ x y, x ≠ y → 0 ≤ w x y
  /-- The two weights of a pair of distinct vertices sum to at least `b`. -/
  lower : ∀ x y, x ≠ y → b ≤ w x y + w y x
  /-- The two weights of a pair of distinct vertices sum to at most `1`. -/
  upper : ∀ x y, x ≠ y → w x y + w y x ≤ 1

namespace WeightedFASInstance

variable {V : Type*} {b : ℝ}

open scoped Classical in
/-- **Cost of an order for weighted feedback arc set on tournaments.** For an instance on a finite
set `V` of vertices and a strict total order `<` on `V`, the cost of `<` is the sum of `w x y` over
the ordered pairs `(x, y)` of vertices with `y < x`: the total weight of the ordered pairs that the
order places the other way round.

Source: introduced here, for the objective of Weighted FAS Tournament of Kenyon-Mathieu and Schudy
(STOC 2007, ACM, https://doi.org/10.1145/1250790.1250806, Section 1, Problem 1; the camera-ready
version (the version read)), which is stated there for a total order of a finite set of vertices. -/
noncomputable def cost [Fintype V] (I : WeightedFASInstance V b) (r : StrictTotalOrder V) : ℝ :=
  ∑ x, ∑ y, if r.lt y x then I.w x y else 0

/-- **Optimal orders for weighted feedback arc set on tournaments.** For an instance on a finite set
of vertices, a strict total order is optimal if its cost is at most the cost of every strict total
order of the vertices.

Source: introduced here, for the output of Weighted FAS Tournament of Kenyon-Mathieu and Schudy
(STOC 2007, ACM, https://doi.org/10.1145/1250790.1250806, Section 1, Problem 1; the camera-ready
version (the version read)), which is stated there as a total order of minimum cost. -/
def IsOptimal [Fintype V] (I : WeightedFASInstance V b) (r : StrictTotalOrder V) : Prop :=
  ∀ r' : StrictTotalOrder V, I.cost r ≤ I.cost r'

-- The cost of an order is nonnegative.
theorem cost_nonneg [Fintype V] (I : WeightedFASInstance V b) (r : StrictTotalOrder V) :
    0 ≤ I.cost r := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs with h
  · exact I.nonneg x y fun hxy => r.irrefl x (hxy ▸ h)
  · exact le_rfl

-- An order of cost `0` is optimal.
theorem isOptimal_of_cost_eq_zero [Fintype V] {I : WeightedFASInstance V b}
    {r : StrictTotalOrder V} (h : I.cost r = 0) : I.IsOptimal r :=
  fun r' => h ▸ I.cost_nonneg r'

-- The weight of an ordered pair that the order places the other way round is at most the cost.
open scoped Classical in
theorem w_le_cost [Fintype V] (I : WeightedFASInstance V b) (r : StrictTotalOrder V) {x y : V}
    (h : r.lt y x) : I.w x y ≤ I.cost r := by
  have hterm : ∀ x' y' : V, 0 ≤ if r.lt y' x' then I.w x' y' else 0 := fun x' y' => by
    split_ifs with h'
    · exact I.nonneg x' y' fun hxy => r.irrefl x' (hxy ▸ h')
    · exact le_rfl
  calc I.w x y = if r.lt y x then I.w x y else 0 := by rw [ite_eq_left h]
    _ ≤ ∑ y', if r.lt y' x then I.w x y' else 0 :=
        Finset.single_le_sum (fun y' _ => hterm x y') (Finset.mem_univ y)
    _ ≤ I.cost r :=
        Finset.single_le_sum (f := fun x' => ∑ y', if r.lt y' x' then I.w x' y' else 0)
          (fun x' _ => Finset.sum_nonneg fun y' _ => hterm x' y') (Finset.mem_univ x)

open scoped Classical in
/-- **The unweighted instance of a tournament.** For a tournament on a set `V` of vertices, given as
a relation `T` such that exactly one of `T x y` and `T y x` holds for all distinct vertices `x` and
`y`, the instance for `b = 1` with `w x y = 1` if `T x y` and `w x y = 0` otherwise.

Source: introduced here, for the unweighted problem of Kenyon-Mathieu and Schudy (STOC 2007, ACM,
https://doi.org/10.1145/1250790.1250806, Section 1, after Problem 1; the camera-ready version (the
version read)), which is stated there as the special case `w_ij = 1` if `(i, j)` is an edge and
`w_ij = 0` otherwise. -/
noncomputable def ofTournament (T : V → V → Prop) (hT : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) :
    WeightedFASInstance V 1 where
  w x y := if T x y then 1 else 0
  nonneg x y _ := by split_ifs <;> norm_num
  lower x y h := by
    by_cases hxy : T x y
    · simp [hxy, (hT x y h).1 hxy]
    · have hyx : T y x := by_contra fun hyx => hxy ((hT x y h).2 hyx)
      simp [hxy, hyx]
  upper x y h := by
    by_cases hxy : T x y
    · simp [hxy, (hT x y h).1 hxy]
    · have hyx : T y x := by_contra fun hyx => hxy ((hT x y h).2 hyx)
      simp [hxy, hyx]

-- For distinct vertices, each ranking places `x` before `y` or `y` before `x`, but not both.
open scoped Classical in
theorem card_lt_add_card_lt {m : ℕ} (π : Fin m → StrictTotalOrder V) {x y : V} (h : x ≠ y) :
    (univ.filter fun j => (π j).lt x y).card + (univ.filter fun j => (π j).lt y x).card = m := by
  have : (univ.filter fun j => (π j).lt y x) = univ.filter fun j => ¬(π j).lt x y := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h1 h2 => (π j).irrefl x ((π j).trans h2 h1),
      fun h1 => ((π j).total h).resolve_left h1⟩
  rw [this, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

-- The two Kemeny–Young weights of a pair of distinct vertices sum to `1`.
open scoped Classical in
theorem kemenyYoung_w_add_w {m : ℕ} [NeZero m] (π : Fin m → StrictTotalOrder V) {x y : V}
    (h : x ≠ y) :
    ((univ.filter fun j => (π j).lt x y).card : ℝ) / m +
      ((univ.filter fun j => (π j).lt y x).card : ℝ) / m = 1 := by
  rw [← add_div, ← Nat.cast_add, card_lt_add_card_lt π h,
    div_self (Nat.cast_ne_zero.2 (NeZero.ne m))]

open scoped Classical in
/-- **Kemeny–Young instances of weighted feedback arc set.** For a set `V` of vertices and rankings
`π_1, …, π_m` of `V`, strict total orders, with `m ≥ 1`, the instance for `b = 1` whose weight
`w x y` is the fraction of the rankings `π_j` that place `x` before `y`.

Source: introduced here, for the Kemeny–Young rank aggregation of Kenyon-Mathieu and Schudy (STOC
2007, ACM, https://doi.org/10.1145/1250790.1250806, Section 1; the camera-ready version (the version
read)), which is described there in words, as an application of Weighted FAS Tournament to the
aggregation of input rankings, with no formula for the weights. -/
noncomputable def kemenyYoung {m : ℕ} [NeZero m] (π : Fin m → StrictTotalOrder V) :
    WeightedFASInstance V 1 where
  w x y := ((univ.filter fun j => (π j).lt x y).card : ℝ) / m
  nonneg x y _ := by positivity
  lower x y h := (kemenyYoung_w_add_w π h).ge
  upper x y h := (kemenyYoung_w_add_w π h).le

-- The weight of the Kemeny–Young instance.
open scoped Classical in
@[simp] theorem kemenyYoung_w {m : ℕ} [NeZero m] (π : Fin m → StrictTotalOrder V) (x y : V) :
    (kemenyYoung π).w x y = ((univ.filter fun j => (π j).lt x y).card : ℝ) / m :=
  rfl

-- Counting the disagreements ranking by ranking, or pair by pair.
open scoped Classical in
private theorem sum_card_eq [Fintype V] {m : ℕ} (π : Fin m → StrictTotalOrder V)
    (r : StrictTotalOrder V) :
    ∑ j, ((univ ×ˢ univ).filter fun p : V × V => (π j).lt p.1 p.2 ∧ r.lt p.2 p.1).card =
      ∑ x, ∑ y, if r.lt y x then (univ.filter fun j => (π j).lt x y).card else 0 := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : r.lt y x <;> simp [h]

-- The cost of an order for a Kemeny–Young instance, with the disagreements counted pair by pair.
open scoped Classical in
private theorem cost_kemenyYoung_eq_card [Fintype V] {m : ℕ} [NeZero m]
    (π : Fin m → StrictTotalOrder V) (r : StrictTotalOrder V) :
    (kemenyYoung π).cost r =
      (∑ j, ((univ ×ˢ univ).filter fun p : V × V =>
        (π j).lt p.1 p.2 ∧ r.lt p.2 p.1).card : ℝ) / m := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [eq_div_iff hm, ← Nat.cast_sum, sum_card_eq, cost, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : r.lt y x
  · simp only [h, ite_true, kemenyYoung_w]
    exact div_mul_cancel₀ _ hm
  · simp [h]

open scoped Classical in
/-- **The cost of an order for a Kemeny–Young instance is its average number of disagreements.**
For a finite set $V$ of vertices, rankings $\pi_1, \dots, \pi_m$ of $V$ with $m \ge 1$ and a
strict total order $<$ on $V$, the cost of $<$ for the Kemeny–Young instance of the rankings is
$K / m$, where $K$ is the Kemeny score of $<$ for the rankings: the sum over $j$ of the Kendall tau
distance between $\pi_j$ and $<$, the number of pairs of vertices on which they disagree.

Source: derived here, for the Kemeny–Young rank aggregation of Kenyon-Mathieu and Schudy (STOC 2007,
ACM, https://doi.org/10.1145/1250790.1250806, Section 1; the camera-ready version (the version
read)), which is stated there as finding a ranking of minimum average number of pairs of vertices in
different orders from the input rankings. -/
theorem kemenyYoung_cost [Fintype V] [DecidableEq V] {m : ℕ} [NeZero m]
    (π : Fin m → StrictTotalOrder V) (r : StrictTotalOrder V) :
    (kemenyYoung π).cost r = (kemenyScore π r : ℝ) / m := by
  rw [cost_kemenyYoung_eq_card, kemenyScore, Nat.cast_sum]
  rfl

-- The optimal orders of a Kemeny–Young instance are the Kemeny rankings of its rankings.
open scoped Classical in
theorem kemenyYoung_isOptimal_iff [Fintype V] [DecidableEq V] {m : ℕ} [NeZero m]
    (π : Fin m → StrictTotalOrder V) (r : StrictTotalOrder V) :
    (kemenyYoung π).IsOptimal r ↔ IsKemenyRanking π r := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  simp only [IsOptimal, IsKemenyRanking, kemenyYoung_cost, div_le_div_iff_of_pos_right hm,
    Nat.cast_le]

end WeightedFASInstance

end MathlibExt.GameTheory.SocialChoice.WeightedFeedbackArcSet
