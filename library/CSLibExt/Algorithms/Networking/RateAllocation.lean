/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import MathlibExt.Geometry.LinearProgramming

/-!
# Network model and feasible rate allocations

A finite rate network has positive real link capacities and a nonnegative real routing matrix.
A rate allocation is feasible when all rates are nonnegative and the weighted sum of rates on
each link is at most its capacity. A link is saturated at equality, and a source uses the links
where its column has positive entries. The no-load-sharing special case uses only zero and one;
the general model permits entries above one (traffic duplicated on a link).

The feasible set uses `LinearProgram.feasible` with zero objective, and its convexity follows
from `LinearProgram.convex_feasible` (both in `MathlibExt.Geometry.LinearProgramming`).
It is a finite intersection of closed linear halfspaces and is bounded exactly when each source
uses some link: a source using no link can be assigned any nonnegative rate without changing
other rates or any link load. A common strictly positive rate is always feasible. There is no
nonemptiness assumption on either index set.

## References

* Jean-Yves Le Boudec, *Rate adaptation, Congestion Control and Fairness: A Tutorial*, EPFL,
  version of 1 November 2021, §1.2.1, “Network Model” and Definition 1.2.2(1), p. 10.
  <https://leboudec.github.io/leboudec/latex/cc/LEB3132.pdf>
  The polyhedral, boundedness and positive-feasibility facts below follow from the model.
-/

public section

namespace Cslib.Algorithms.Networking

open Matrix

/-- **Finite rate network.** There are `L` links and `S` sources, indexed by `Fin L` and
`Fin S`; either may be empty. Each real capacity `capacity l` is strictly positive. Each
routing coefficient `routing l s` is nonnegative and measures the traffic of source `s`
carried by link `l` per unit of source rate. There is no upper bound or normalization imposed
on these coefficients, so duplication of traffic is allowed.

Source: Jean-Yves Le Boudec, *Rate adaptation, Congestion Control and Fairness: A Tutorial*,
§1.2.1, “Network Model”, p. 10 (1 November 2021). -/
structure RateNetwork (L S : ℕ) where
  /-- **Capacity.** The real capacity of each link. -/
  capacity : Fin L → ℝ
  /-- **Routing matrix.** Entry `(l, s)` is the load on `l` per unit of rate at `s`. -/
  routing : Matrix (Fin L) (Fin S) ℝ
  /-- **Positive capacities.** Every link has strictly positive capacity. -/
  capacity_pos : ∀ l, 0 < capacity l
  /-- **Nonnegative routing.** Every entry of the routing matrix is nonnegative. -/
  routing_nonneg : ∀ l s, 0 ≤ routing l s

namespace RateNetwork

open MathlibExt.Geometry.LinearProgrammingWanted.ConvexGeometry (LinearProgram)

variable {L S : ℕ} (N : RateNetwork L S)

/-- **Feasible rate allocations.** A real rate vector `x` lies in `N.feasible` precisely when
all its entries are nonnegative and `∑ s, N.routing l s * x s ≤ N.capacity l` on every link
`l`. This is the feasible set of the linear program with routing matrix `N.routing`,
right-hand side `N.capacity` and zero objective. With no links the capacity constraints
are vacuous; with no sources the link loads are zero (empty sums).

Source: [J.-Y. Le Boudec, *Rate Adaptation, Congestion Control and Fairness: A Tutorial*
(§1.2.1, p. 10)][leboudec2021rate] for the feasibility inequalities. Strictly positive
capacities, allowing empty index sets and using a zero objective are conventions here. -/
def feasible : Set (Fin S → ℝ) :=
  LinearProgram.feasible (⟨0, N.capacity, N.routing⟩ : LinearProgram S L)

/-- **Feasibility criterion.** A rate vector belongs to the feasible set exactly when every
rate is nonnegative and every link load is at most its capacity. -/
theorem mem_feasible_iff {x : Fin S → ℝ} :
    x ∈ N.feasible ↔ (∀ s, 0 ≤ x s) ∧ ∀ l, (∑ s, N.routing l s * x s) ≤ N.capacity l :=
  (LinearProgram.mem_feasible_iff _).trans and_comm

/-- **Route of a source.** The route of `s` consists exactly of links `l` with
`N.routing l s > 0`; this set may be empty. -/
def route (s : Fin S) : Set (Fin L) := {l | 0 < N.routing l s}

/-- **Route membership criterion.** A link belongs to the source's route exactly when its
routing coefficient for that source is strictly positive. -/
theorem mem_route_iff {l : Fin L} {s : Fin S} : l ∈ N.route s ↔ 0 < N.routing l s :=
  Iff.rfl

/-- **Binary routing.** In the no-load-sharing special case each routing coefficient
is zero or one. This condition does not require a source to use any link. -/
def IsBinary : Prop := ∀ l s, N.routing l s = 0 ∨ N.routing l s = 1

/-- **Binary routing criterion.** The routing is binary exactly when every matrix entry
is zero or one. -/
theorem isBinary_iff : N.IsBinary ↔ ∀ l s, N.routing l s = 0 ∨ N.routing l s = 1 :=
  Iff.rfl

/-- **Saturated link.** A link `l` is saturated at the rate vector `x` if its weighted load
`∑ s, N.routing l s * x s` equals its capacity. The condition itself does not assert that
`x` is feasible. This is Definition 1.2.2(1) of Le Boudec, §1.2.1, p. 10. -/
def Saturated (x : Fin S → ℝ) (l : Fin L) : Prop := (N.routing *ᵥ x) l = N.capacity l

/-- **Saturation criterion.** A link is saturated at a rate vector exactly when its weighted
load equals its capacity, without a feasibility assumption on the vector. -/
theorem saturated_iff {x : Fin S → ℝ} {l : Fin L} :
    N.Saturated x l ↔ (∑ s, N.routing l s * x s) = N.capacity l :=
  Iff.rfl

/-- **Halfspace representation of feasible allocations.** The feasible set is the intersection
of `S` nonnegativity halfspaces (coordinate projections) and `L` capacity halfspaces (coordinate
projections after multiplication by the routing matrix). An empty intersection is the whole
space. -/
theorem feasible_eq_iInter :
    N.feasible = (⋂ s : Fin S, (LinearMap.proj (R := ℝ) s) ⁻¹' Set.Ici (0 : ℝ)) ∩
      (⋂ l : Fin L,
        (LinearMap.proj l ∘ₗ Matrix.mulVecLin N.routing) ⁻¹' Set.Iic (N.capacity l)) := by
  ext x
  simp [mem_feasible_iff, Matrix.mulVec, dotProduct]

/-- **Convexity of the feasible set.** For any finite rate network, the feasible set is convex
by convexity of the associated linear program's feasible set. -/
theorem convex_feasible : Convex ℝ N.feasible :=
  LinearProgram.convex_feasible (⟨0, N.capacity, N.routing⟩ : LinearProgram S L)

/-- **Positive feasible allocation.** There is a single real rate `r > 0` such that assigning
`r` to every source is feasible. For no links one may use `1`; for no sources this is a
vacuously positive empty vector. -/
theorem exists_pos_const_mem_feasible : ∃ r : ℝ, 0 < r ∧ (fun _ => r) ∈ N.feasible := by
  rcases isEmpty_or_nonempty (Fin L) with h | h
  · exact ⟨1, zero_lt_one, N.mem_feasible_iff.2 ⟨fun _ => zero_le_one, fun l => isEmptyElim l⟩⟩
  let weight (l : Fin L) : ℝ := ∑ s, N.routing l s
  let bound (l : Fin L) : ℝ := N.capacity l / (1 + weight l)
  have hweight (l : Fin L) : 0 ≤ weight l :=
    Finset.sum_nonneg fun s _ => N.routing_nonneg l s
  have hden (l : Fin L) : 0 < 1 + weight l := add_pos_of_pos_of_nonneg zero_lt_one (hweight l)
  obtain ⟨l₀, -, hmin⟩ := Finset.exists_min_image Finset.univ bound Finset.univ_nonempty
  have hpos : 0 < bound l₀ := div_pos (N.capacity_pos l₀) (hden l₀)
  refine ⟨bound l₀, hpos, N.mem_feasible_iff.2 ⟨fun _ => hpos.le, fun l => ?_⟩⟩
  rw [← Finset.sum_mul]
  calc
    weight l * bound l₀ ≤ (1 + weight l) * bound l₀ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hpos.le
    _ = bound l₀ * (1 + weight l) := mul_comm _ _
    _ ≤ N.capacity l := (le_div_iff₀ (hden l)).1 (hmin l (Finset.mem_univ l))

/-- **Rate of an unused source.** If `s` uses no link, replacing its rate in a feasible
allocation by any nonnegative `r` keeps the allocation feasible and the other rates unchanged. -/
theorem update_mem_feasible_of_route_empty {x : Fin S → ℝ} (hx : x ∈ N.feasible)
    {s : Fin S} (hs : N.route s = ∅) {r : ℝ} (hr : 0 ≤ r) :
    Function.update x s r ∈ N.feasible := by
  have hx' := N.mem_feasible_iff.1 hx
  have hzero (l : Fin L) : N.routing l s = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (N.routing_nonneg l s)
    have hm : l ∈ N.route s := N.mem_route_iff.2 h
    exact (hs ▸ hm).elim
  refine N.mem_feasible_iff.2 ⟨fun j => ?_, fun l => ?_⟩
  · by_cases h : j = s
    · simpa [h] using hr
    · simpa [Function.update_of_ne h] using hx'.1 j
  · calc
      _ = ∑ j, N.routing l j * x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j = s
        · simp [h, hzero l]
        · rw [Function.update_of_ne h]
      _ ≤ N.capacity l := hx'.2 l

/-- **Coordinate bound on a used link.** If `s` uses `l`, its feasible rate is at most
`N.capacity l / N.routing l s`. The denominator is strictly positive by route membership. -/
theorem rate_le_div_of_mem_route {x : Fin S → ℝ} (hx : x ∈ N.feasible)
    {s : Fin S} {l : Fin L} (hl : l ∈ N.route s) : x s ≤ N.capacity l / N.routing l s := by
  have hx' := N.mem_feasible_iff.1 hx
  have hpos := N.mem_route_iff.1 hl
  apply (le_div_iff₀ hpos).2
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => N.routing l j * x j)
    (fun j _ => mul_nonneg (N.routing_nonneg l j) (hx'.1 j)) (Finset.mem_univ s)).trans (hx'.2 l)

/-- **Boundedness of feasible allocations.** In the usual finite-product metric on rate
vectors, the feasible polyhedron is bounded exactly when each source uses at least one link.
With no sources the condition is vacuous and the feasible set is bounded. -/
theorem isBounded_feasible_iff : Bornology.IsBounded N.feasible ↔ ∀ s, (N.route s).Nonempty := by
  constructor
  · intro h s
    by_contra hs
    obtain ⟨x, -, hx⟩ := N.exists_pos_const_mem_feasible
    have hbounded := h.image_eval s
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.1 hbounded
    let r : ℝ := max 0 R + 1
    have hr : 0 ≤ r := add_nonneg (le_max_left _ _) zero_le_one
    have hlt : R < r := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    have hm : r ∈ Function.eval s '' N.feasible :=
      ⟨Function.update (fun _ => x) s r,
        N.update_mem_feasible_of_route_empty hx (Set.not_nonempty_iff_eq_empty.mp hs) hr,
        by simp⟩
    have hle := Metric.mem_closedBall.mp (hR hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr] at hle
    exact (not_lt_of_ge hle) hlt
  · intro h
    refine Bornology.forall_isBounded_image_eval_iff.1 fun s => ?_
    obtain ⟨l, hl⟩ := h s
    refine (Metric.isBounded_Icc 0 (N.capacity l / N.routing l s)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(N.mem_feasible_iff.1 hx).1 s, N.rate_le_div_of_mem_route hx hl⟩

end RateNetwork

end Cslib.Algorithms.Networking
