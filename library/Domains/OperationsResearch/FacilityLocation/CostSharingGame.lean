/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.OperationsResearch.FacilityLocation.FacilityLocationLP
public import MathlibExt.GameTheory.ShapleyValue
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.MetricSpace.BundledFun
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The cooperative facility location game

A facility location instance (`FacilityLocationInstance`) has facilities $i$ with real opening
costs $f_i$, agents $j$, and real connection costs $d(i, j)$; the definitions do not need the costs
to be nonnegative, and the results that do assume it. It is metric
(`FacilityLocationInstance.IsMetric`) if the connection costs extend to a pseudometric on the
facilities and the agents together. For finitely many facilities, at least one of them, and
finitely many agents, the associated cost-sharing game (`FacilityLocationInstance.costGame`)
charges a nonempty coalition $S$ of agents the least cost of opening a nonempty set $F$ of
facilities and connecting each agent of $S$ to a nearest open facility, and charges the empty
coalition $0$. Its worths are read as costs, as in the approximate cores of
`MathlibExt.GameTheory.ApproximateCore`.

## Main results

* `FacilityLocationInstance.costGame_charFun_union_le`: with nonnegative opening and connection
  costs, the game is subadditive, $c(S \cup T) \le c(S) + c(T)$.

## References

* The repository page [Cooperative facility location game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GameTheory/cooperative-games/approximate-cores/cooperative-facility-location-game.md),
  which credits Kamal Jain and Mohammad Mahdian, "Cost Sharing", Algorithmic Game Theory,
  Cambridge University Press, 2007 (not read; unverified).
-/

public section

namespace Domains.OperationsResearch.FacilityLocation

open Finset
open MathlibExt.GameTheory.ShapleyValue (CoopGame)

variable {I J : Type*}

/-- **Facility location instance.** A facility location instance has facilities $i$ with opening
costs $f_i$, agents $j$, and connection costs $d(i, j)$, all real numbers.

The definition does not need the costs to be nonnegative. The Lean form is introduced here.

Source: as defined on the repository page [Cooperative facility location game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GameTheory/cooperative-games/approximate-cores/cooperative-facility-location-game.md),
which credits Kamal Jain and Mohammad Mahdian, "Cost Sharing", Algorithmic Game Theory, Cambridge
University Press, 2007 (not read; unverified). -/
structure FacilityLocationInstance (I J : Type*) where
  /-- The opening cost $f_i$ of facility $i$. -/
  openingCost : I → ℝ
  /-- The connection cost $d(i, j)$ between facility $i$ and agent $j$. -/
  connectionCost : I → J → ℝ

namespace FacilityLocationInstance

variable (P : FacilityLocationInstance I J)

/-- **Metric facility location instance.** A facility location instance, with facilities $i$,
agents $j$ and connection costs $d(i, j)$, is metric if its connection costs extend to a
pseudometric on the facilities and the agents together, in which distinct points may be at
distance $0$: there is a pseudometric $\rho$ on the disjoint union of the facilities and the agents
with $\rho(i, j) = d(i, j)$ for every facility $i$ and every agent $j$.

A facility and an agent at the same place are distinct points at distance $0$, so the extension is
a pseudometric rather than a metric. The Lean form is introduced here.

Source: as defined on the repository page [Cooperative facility location game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GameTheory/cooperative-games/approximate-cores/cooperative-facility-location-game.md),
which credits Kamal Jain and Mohammad Mahdian, "Cost Sharing", Algorithmic Game Theory, Cambridge
University Press, 2007 (not read; unverified). -/
def IsMetric : Prop :=
  ∃ ρ : PseudoMetric (I ⊕ J) ℝ, ∀ i j, ρ (.inl i) (.inr j) = P.connectionCost i j

-- Unfolds `IsMetric` for use through the public API.
theorem isMetric_iff : P.IsMetric ↔
    ∃ ρ : PseudoMetric (I ⊕ J) ℝ, ∀ i j, ρ (.inl i) (.inr j) = P.connectionCost i j :=
  Iff.rfl

/- The cost of a finite coalition `A`: `0` if `A` is empty, and otherwise the least
`∑ i ∈ F, f i + ∑ j ∈ A, min_{i ∈ F} d i j` over the nonempty sets `F` of facilities. -/
private noncomputable def coalitionCost [Fintype I] [Nonempty I] (A : Finset J) : ℝ := by
  classical
  exact if A = ∅ then 0 else
    (univ : Finset {F : Finset I // F.Nonempty}).inf'
      (univ_nonempty_iff.mpr ⟨⟨{Classical.arbitrary I}, singleton_nonempty _⟩⟩)
      fun F => ∑ i ∈ F.1, P.openingCost i + ∑ j ∈ A, F.1.inf' F.2 fun i => P.connectionCost i j

/-- **The cooperative facility location game.** Let a facility location instance have finitely
many facilities $i$, at least one of them, with opening costs $f_i$, and finitely many agents $j$,
with connection costs $d(i, j)$. Its cost-sharing game assigns to the empty coalition the cost
$c(\emptyset) = 0$, and to each nonempty coalition $S$ of agents the cost $c(S)$, the minimum over
the nonempty sets $F$ of opened facilities of
$\sum_{i \in F} f_i + \sum_{j \in S} \min_{i \in F} d(i, j)$. Opening no facility connects no
agent, so for a nonempty coalition only nonempty sets $F$ count.

The definition does not need the costs to be nonnegative. The game is a cooperative game whose
worths are read as costs. The Lean form is introduced here.

Source: as defined on the repository page [Cooperative facility location game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GameTheory/cooperative-games/approximate-cores/cooperative-facility-location-game.md),
which credits Kamal Jain and Mohammad Mahdian, "Cost Sharing", Algorithmic Game Theory, Cambridge
University Press, 2007 (not read; unverified). -/
noncomputable def costGame [Fintype I] [Nonempty I] [Fintype J] : CoopGame J where
  charFun S := by
    classical
    exact P.coalitionCost (univ.filter (· ∈ S))
  empty := by simp [coalitionCost]

private theorem costGame_charFun_coe [Fintype I] [Nonempty I] [Fintype J] (T : Finset J) :
    P.costGame.charFun T = P.coalitionCost T := by
  simp only [costGame]
  congr 1
  ext j
  simp

-- Characterizes `costGame` for use through the public API: the cost of a nonempty finite
-- coalition is the least cost over the nonempty sets of opened facilities.
theorem isLeast_costGame_charFun [Fintype I] [Nonempty I] [Fintype J] (T : Finset J)
    (hT : T.Nonempty) :
    IsLeast (Set.range fun F : {F : Finset I // F.Nonempty} =>
        ∑ i ∈ F.1, P.openingCost i + ∑ j ∈ T, F.1.inf' F.2 fun i => P.connectionCost i j)
      (P.costGame.charFun T) := by
  classical
  rw [costGame_charFun_coe]
  simp only [coalitionCost, hT.ne_empty, ite_false]
  constructor
  · obtain ⟨F, -, hF⟩ := exists_mem_eq_inf' (univ_nonempty_iff.mpr
      ⟨⟨{Classical.arbitrary I}, singleton_nonempty (Classical.arbitrary I)⟩⟩)
      (fun F : {F : Finset I // F.Nonempty} => ∑ i ∈ F.1, P.openingCost i +
          ∑ j ∈ T, F.1.inf' F.2 fun i => P.connectionCost i j)
    exact ⟨F, hF.symm⟩
  · rintro _ ⟨F, rfl⟩
    exact inf'_le _ (mem_univ F)

private theorem costGame_charFun_coe_union_le [Fintype I] [Nonempty I] [Fintype J]
    [DecidableEq J] (hf : ∀ i, 0 ≤ P.openingCost i) (hd : ∀ i j, 0 ≤ P.connectionCost i j)
    (A B : Finset J) :
    P.costGame.charFun ↑(A ∪ B) ≤ P.costGame.charFun A + P.costGame.charFun B := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [P.costGame.empty]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [P.costGame.empty]
  obtain ⟨⟨⟨FA, hFA⟩, hA'⟩, -⟩ := P.isLeast_costGame_charFun A hA
  obtain ⟨⟨⟨FB, hFB⟩, hB'⟩, -⟩ := P.isLeast_costGame_charFun B hB
  have hAB := (P.isLeast_costGame_charFun (A ∪ B) (hA.mono subset_union_left)).2
    ⟨⟨FA ∪ FB, hFA.mono subset_union_left⟩, rfl⟩
  rw [← hA', ← hB']
  refine hAB.trans ?_
  simp only
  -- Opening the facilities of both sets costs at most opening each set.
  have hf : ∑ i ∈ FA ∪ FB, P.openingCost i ≤
      ∑ i ∈ FA, P.openingCost i + ∑ i ∈ FB, P.openingCost i := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf i)
  -- With both sets open, every agent is at least as near an open facility.
  set g : J → ℝ := fun j => (FA ∪ FB).inf' (hFA.mono subset_union_left)
    fun i => P.connectionCost i j with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j =>
    le_inf' _ _ fun i _ => hd i j
  have hd : ∑ j ∈ A ∪ B, g j ≤ ∑ j ∈ A, g j + ∑ j ∈ B, g j := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => hg0 j)
  have hdA : ∑ j ∈ A, g j ≤ ∑ j ∈ A, FA.inf' hFA fun i => P.connectionCost i j :=
    sum_le_sum fun j _ => inf'_mono _ subset_union_left hFA
  have hdB : ∑ j ∈ B, g j ≤ ∑ j ∈ B, FB.inf' hFB fun i => P.connectionCost i j :=
    sum_le_sum fun j _ => inf'_mono _ subset_union_right hFB
  linarith

/-- **The cooperative facility location game is subadditive.** Take a facility location instance
with finitely many facilities $i$, at least one, with opening costs $f_i \ge 0$, and finitely many
agents $j$, with connection costs $d(i, j) \ge 0$. Its cost-sharing game charges the empty
coalition $c(\emptyset) = 0$ and a nonempty coalition $S$ of agents the least value of
$\sum_{i \in F} f_i + \sum_{j \in S} \min_{i \in F} d(i, j)$ over the nonempty sets $F$ of
facilities. Then $c(S \cup T) \le c(S) + c(T)$ for any two coalitions $S$ and $T$; they need not
be disjoint, and the instance need not be metric.

Source: Derived here from the [Cooperative facility location game](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/GameTheory/cooperative-games/approximate-cores/cooperative-facility-location-game.md),
which credits Kamal Jain and Mohammad Mahdian, "Cost Sharing", Algorithmic Game Theory, Cambridge
University Press, 2007 (not read; unverified). -/
theorem costGame_charFun_union_le [Fintype I] [Nonempty I] [Fintype J]
    (hf : ∀ i, 0 ≤ P.openingCost i) (hd : ∀ i j, 0 ≤ P.connectionCost i j) (S T : Set J) :
    P.costGame.charFun (S ∪ T) ≤ P.costGame.charFun S + P.costGame.charFun T := by
  classical
  have h := P.costGame_charFun_coe_union_le hf hd S.toFinset T.toFinset
  rwa [coe_union, Set.coe_toFinset, Set.coe_toFinset] at h

-- Relates `costGame` to main's integral facility location optimum for use through the public API.
theorem costGame_charFun_eq_opt [Fintype I] [Nonempty I] [Fintype J]
    (hf : ∀ i, 0 ≤ P.openingCost i) (hd : ∀ i j, 0 ≤ P.connectionCost i j) (T : Finset J) :
    (P.costGame.charFun T : EReal) =
      opt P.openingCost (fun i (j : T) => P.connectionCost i j) IntegralFeasible := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · -- With no customers, closing every facility is optimal and costs `0`.
    rw [coe_empty, P.costGame.empty, opt_eq_iInf]
    apply le_antisymm
    · refine le_iInf fun y => le_iInf fun x => le_iInf fun h => ?_
      rw [cost_apply, EReal.coe_le_coe_iff]
      refine add_nonneg (sum_nonneg fun i _ => ?_) (sum_nonneg fun j _ => ?_)
      · exact mul_nonneg (hf i) (h.mixed.relaxed.opening_nonneg i)
      · exact (notMem_empty _ j.2).elim
    · have hfeas : IntegralFeasible (fun _ : I => (0 : ℝ))
          (fun (_ : I) (_ : (∅ : Finset J)) => (0 : ℝ)) :=
        ⟨⟨⟨fun _ => le_rfl, fun _ _ => le_rfl, fun j => (notMem_empty _ j.2).elim,
          fun _ _ => le_rfl, fun _ => zero_le_one⟩, fun _ => Or.inl rfl⟩, fun _ _ => Or.inl rfl⟩
      refine iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hfeas ?_))
      rw [cost_apply]
      simp
  have : Nonempty T := hT.to_subtype
  have hchar := (uncapacitated_facility_location_lp_bounds P.openingCost
    (fun i (j : T) => P.connectionCost i j) hf (fun i j => hd i j)).1
  obtain ⟨⟨⟨F, hF⟩, hFeq⟩, hlow⟩ := P.isLeast_costGame_charFun T hT
  rw [opt_eq_iInf]
  apply le_antisymm
  · -- Every integral solution opens a nonempty set and serves each agent from it.
    refine le_iInf fun y => le_iInf fun x => le_iInf fun h => ?_
    obtain ⟨S, a, ha, -, -, hcost⟩ := (hchar y x).1 h
    have hS : S.Nonempty := ⟨a ⟨hT.choose, hT.choose_spec⟩, ha _⟩
    rw [hcost, EReal.coe_le_coe_iff]
    refine (hlow ⟨⟨S, hS⟩, rfl⟩).trans ?_
    have hle : ∑ j ∈ T, S.inf' hS (fun i => P.connectionCost i j) ≤
        ∑ j : T, P.connectionCost (a j) j := by
      rw [← sum_coe_sort T (fun j => S.inf' hS fun i => P.connectionCost i j)]
      exact sum_le_sum fun j _ => inf'_le (fun i => P.connectionCost i j) (ha j)
    exact add_le_add le_rfl hle
  · -- Opening a cheapest set and serving each agent from a nearest open facility attains it.
    choose a ha had using fun j : T => exists_mem_eq_inf' hF fun i => P.connectionCost i j
    have hcost : cost P.openingCost (fun i (j : T) => P.connectionCost i j)
        (fun i => if i ∈ F then 1 else 0) (fun i j => if i = a j then 1 else 0) =
        ∑ i ∈ F, P.openingCost i + ∑ j : T, P.connectionCost (a j) j := by
      rw [cost_apply]
      congr 1
      · simp [mul_ite]
      · refine sum_congr rfl fun j _ => ?_
        simp only [mul_ite, mul_one, mul_zero]
        simp
    have hfeas : IntegralFeasible (fun i => if i ∈ F then 1 else 0)
        (fun i (j : T) => if i = a j then 1 else 0) :=
      (hchar _ _).2 ⟨F, a, ha, fun i => rfl, fun i j => rfl, hcost⟩
    refine iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hfeas ?_))
    rw [hcost, ← hFeq, EReal.coe_le_coe_iff]
    refine le_of_eq (congrArg _ ?_)
    rw [← sum_coe_sort T (fun j => F.inf' hF fun i => P.connectionCost i j)]
    exact sum_congr rfl fun j _ => (had j).symm

end FacilityLocationInstance

end Domains.OperationsResearch.FacilityLocation
