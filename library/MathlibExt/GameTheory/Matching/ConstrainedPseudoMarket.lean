/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Bornology.Basic

/-!
# Constrained pseudo-market equilibrium

Echenique, Miralles and Zhang allocate objects without money when the feasible assignments form an
arbitrary polytope `C`. An economy has a finite set `I` of agents and a finite set `O` of objects;
an assignment gives agent `i` the amount `x i l ≥ 0` of object `l`. The constraints that bound `C`
from above are written as a finite set `Ω` of linear inequalities with nonnegative coefficients
whose half-spaces cut out the lower contour set of `C` in the nonnegative orthant, with exactly
one inequality `(a⁰, 0)` with right-hand side `0`. That inequality forbids objects; the
inequalities that involve one agent only are that agent's individual constraints and shape its
consumption space; the remaining ones, `Ω*`, get prices. Agent `i` pays `∑_{c ∈ Ω*} aᶜᵢₗ p_c` per
unit of object `l`, every agent has budget `1`, and a pseudo-market equilibrium is an assignment
in `C` in which every agent buys a best affordable bundle of its consumption space, with
complementary slackness for the prices.

## Main definitions

* `ConstrainedAllocationProblem`: the economy and the polytope `C` of feasible assignments.
* `lowerContourSet`: the assignments below some feasible assignment.
* `ConstraintSystem`: the set `Ω` of inequalities, with its normalization.
* `ConstraintSystem.IsForbidden`, `ConstraintSystem.IsIndividual`, `ConstraintSystem.IsPriced`:
  forbidden objects, individual constraints `Ωᵢ` and priced constraints `Ω*`.
* `ConstraintSystem.consumptionSpace`, `ConstraintSystem.personalizedPrice`.
* `ConstraintSystem.IsPseudoMarketEquilibrium`.
* `ConstraintSystem.IsEqualType`, `ConstrainedAllocationProblem.Envies`,
  `ConstraintSystem.IsEqualTypeEnvyFree`.

## Main results

* `ConstraintSystem.isEqualTypeEnvyFree_of_isPseudoMarketEquilibrium`: every pseudo-market
  equilibrium assignment is equal-type envy-free, for all utility functions.

## Implementation notes

Assignments are functions `I → O → ℝ` and an inequality is a pair `(a, b)` of a coefficient
function `a : I → O → ℝ` and a right-hand side `b`, read as `∑ᵢ ∑ₗ a i l * x i l ≤ b`. A utility
function is a function on all bundles `O → ℝ`; only its values on nonnegative bundles matter.
Prices are a function on all inequalities, of which only the values on `Ω*` are read.

## References

* F. Echenique, A. Miralles and J. Zhang, *Constrained pseudo-market equilibrium*, American
  Economic Review 111 (2021), 3699–3732, Sections 2.1–2.7 and 3 (Theorem 1), and Section 9;
  read in the authors' posted copy of the published version.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.ConstrainedPseudoMarket

open Finset

variable {I O : Type*} [Fintype I] [Fintype O]

-- The value `∑ᵢ ∑ₗ a i l * x i l` of the left-hand side of the inequality with coefficients `a`
-- at the assignment `x`.
def pairing (a x : I → O → ℝ) : ℝ :=
  ∑ i, ∑ l, a i l * x i l

/-- **Constrained allocation problem.** An economy has a finite set `I` of agents, a finite set
`O` of objects, an amount `q l > 0` of each object `l`, and for each agent `i` a utility function
`u i` on bundles `O → ℝ`, of which only the values on nonnegative bundles matter. An assignment is
a vector `x = (x i l)` with every `x i l ≥ 0`. A constrained allocation problem adds a polytope
`C` of feasible assignments: a bounded set of assignments that is the intersection of finitely
many closed half-spaces `{x | ∑ᵢ ∑ₗ a i l * x i l ≤ b}`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Sections 2.1–2.3. -/
structure ConstrainedAllocationProblem (I O : Type*) [Fintype I] [Fintype O] where
  /-- The amount `q l` of object `l`. -/
  amount : O → ℝ
  /-- Every amount is positive. -/
  amount_pos : ∀ l, 0 < amount l
  /-- The utility function `u i` of agent `i`. -/
  utility : I → (O → ℝ) → ℝ
  /-- The set `C` of feasible assignments. -/
  feasible : Set (I → O → ℝ)
  /-- Every feasible assignment is an assignment: all its entries are nonnegative. -/
  nonneg : ∀ x ∈ feasible, ∀ i l, 0 ≤ x i l
  /-- `C` is bounded. -/
  bounded : Bornology.IsBounded feasible
  /-- `C` is the intersection of finitely many closed half-spaces. -/
  polyhedron : ∃ H : Finset ((I → O → ℝ) × ℝ), feasible = {x | ∀ h ∈ H, pairing h.1 x ≤ h.2}

/-- **Lower contour set.** The lower contour set of a set `C` of assignments is
`lcs(C) = {x | x ≥ 0 and x ≤ x' for some x' ∈ C}`, the order on `I → O → ℝ` being entrywise.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.5. -/
def lowerContourSet (C : Set (I → O → ℝ)) : Set (I → O → ℝ) :=
  {x | (∀ i l, 0 ≤ x i l) ∧ ∃ x' ∈ C, x ≤ x'}

/-- **Constraint system of a constrained allocation problem.** A finite set `Ω` of linear
inequalities `c = (aᶜ, bᶜ)`, read as `∑ᵢ ∑ₗ aᶜ i l * x i l ≤ bᶜ`, with nonnegative coefficients
`aᶜ ≥ 0` and `bᶜ ≥ 0`, whose half-spaces intersect the nonnegative assignments exactly in the lower
contour set of the feasible set `C`, and which contains exactly one inequality `(a⁰, 0)` with
right-hand side `0`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.5: Lemma 1
and the normalization after Remark 1. -/
structure ConstraintSystem (P : ConstrainedAllocationProblem I O) where
  /-- The inequalities, each a pair of coefficients and a right-hand side. -/
  ineqs : Finset ((I → O → ℝ) × ℝ)
  /-- All coefficients are nonnegative. -/
  coeff_nonneg : ∀ c ∈ ineqs, ∀ i l, 0 ≤ c.1 i l
  /-- All right-hand sides are nonnegative. -/
  rhs_nonneg : ∀ c ∈ ineqs, 0 ≤ c.2
  /-- On nonnegative assignments the inequalities cut out the lower contour set of `C`. -/
  inter_eq : {x | (∀ i l, 0 ≤ x i l) ∧ ∀ c ∈ ineqs, pairing c.1 x ≤ c.2} =
    lowerContourSet P.feasible
  /-- Exactly one inequality has right-hand side `0`. -/
  existsUnique_rhs_eq_zero : ∃! c, c ∈ ineqs ∧ c.2 = 0

namespace ConstraintSystem

variable {P : ConstrainedAllocationProblem I O} (Ω : ConstraintSystem P)

-- The inequality `(a⁰, 0)`, the only one with right-hand side `0`.
noncomputable def zeroIneq : (I → O → ℝ) × ℝ :=
  Classical.choose Ω.existsUnique_rhs_eq_zero.exists

-- `(a⁰, 0)` is an inequality of `Ω` with right-hand side `0`.
theorem zeroIneq_spec : Ω.zeroIneq ∈ Ω.ineqs ∧ Ω.zeroIneq.2 = 0 :=
  Classical.choose_spec Ω.existsUnique_rhs_eq_zero.exists

-- Every inequality of `Ω` with right-hand side `0` is `(a⁰, 0)`.
theorem eq_zeroIneq {c : (I → O → ℝ) × ℝ} (hc : c ∈ Ω.ineqs) (h0 : c.2 = 0) :
    c = Ω.zeroIneq :=
  Ω.existsUnique_rhs_eq_zero.unique ⟨hc, h0⟩ Ω.zeroIneq_spec

/-- **Forbidden object.** Object `l` is forbidden for agent `i` if `a⁰ i l > 0`, where `(a⁰, 0)` is
the inequality of `Ω` with right-hand side `0`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.5. -/
def IsForbidden (i : I) (l : O) : Prop :=
  0 < Ω.zeroIneq.1 i l

/-- **Individual constraint.** An inequality `c` of `Ω` other than `(a⁰, 0)` is an individual
constraint of agent `i` if `aᶜ j l = 0` for every other agent `j` and every object `l`; they form
the set `Ωᵢ`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.5. -/
def IsIndividual (i : I) (c : (I → O → ℝ) × ℝ) : Prop :=
  c ∈ Ω.ineqs ∧ c ≠ Ω.zeroIneq ∧ ∀ j, j ≠ i → ∀ l, c.1 j l = 0

/-- **Priced constraint.** An inequality of `Ω` is priced if it is neither `(a⁰, 0)` nor an
individual constraint of any agent; the priced inequalities form the set `Ω*`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.5. -/
def IsPriced (c : (I → O → ℝ) × ℝ) : Prop :=
  c ∈ Ω.ineqs ∧ c ≠ Ω.zeroIneq ∧ ∀ i, ¬ Ω.IsIndividual i c

/-- **Consumption space.** The consumption space of agent `i` is
`Xᵢ = {xᵢ ≥ 0 | a⁰ᵢ · xᵢ ≤ 0 and aᶜᵢ · xᵢ ≤ bᶜ for every individual constraint c of i}`, where
`aᶜᵢ = (aᶜ i l)_{l ∈ O}`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.5. -/
def consumptionSpace (i : I) : Set (O → ℝ) :=
  {y | (∀ l, 0 ≤ y l) ∧ ∑ l, Ω.zeroIneq.1 i l * y l ≤ 0 ∧
    ∀ c, Ω.IsIndividual i c → ∑ l, c.1 i l * y l ≤ c.2}

open Classical in
/-- **Personalized prices.** Given prices `p c` of the inequalities `c`, of which only those of
the priced inequalities `c ∈ Ω*` are read, agent `i` pays `pᵢ,ₗ = ∑_{c ∈ Ω*} aᶜ i l * p c` per
unit of object `l`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.7. -/
noncomputable def personalizedPrice (p : (I → O → ℝ) × ℝ → ℝ) (i : I) (l : O) : ℝ :=
  ∑ c ∈ Ω.ineqs with Ω.IsPriced c, c.1 i l * p c

/-- **Pseudo-market equilibrium.** A pair `(x*, p*)` of an assignment and prices is a
pseudo-market equilibrium if (1) for every agent `i`, `x*ᵢ` maximizes `uᵢ` over the bundles
`xᵢ ∈ Xᵢ` with `p*ᵢ · xᵢ ≤ 1`, where `p*ᵢ` is the personalized price vector of `i`; (2) `x* ∈ C`;
and (3) `p* c = 0` for every priced inequality `c ∈ Ω*` with `aᶜ · x* < bᶜ`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.7. -/
def IsPseudoMarketEquilibrium (x : I → O → ℝ) (p : (I → O → ℝ) × ℝ → ℝ) : Prop :=
  (∀ i, x i ∈ Ω.consumptionSpace i ∧ ∑ l, Ω.personalizedPrice p i l * x i l ≤ 1 ∧
      ∀ y ∈ Ω.consumptionSpace i, ∑ l, Ω.personalizedPrice p i l * y l ≤ 1 →
        P.utility i y ≤ P.utility i (x i)) ∧
    x ∈ P.feasible ∧
    ∀ c, Ω.IsPriced c → pairing c.1 x < c.2 → p c = 0

/-- **Agents of equal type.** Agents `i` and `j` are of equal type if `Xᵢ = Xⱼ` and
`aᶜᵢ = aᶜⱼ` for every priced inequality `c ∈ Ω*`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.6. -/
def IsEqualType (i j : I) : Prop :=
  Ω.consumptionSpace i = Ω.consumptionSpace j ∧ ∀ c, Ω.IsPriced c → c.1 i = c.1 j

end ConstraintSystem

namespace ConstrainedAllocationProblem

/-- **Envy.** Agent `i` envies agent `j` at an assignment `x` if `uᵢ(xⱼ) > uᵢ(xᵢ)`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.6. -/
def Envies (P : ConstrainedAllocationProblem I O) (x : I → O → ℝ) (i j : I) : Prop :=
  P.utility i (x i) < P.utility i (x j)

end ConstrainedAllocationProblem

namespace ConstraintSystem

variable {P : ConstrainedAllocationProblem I O} (Ω : ConstraintSystem P)

/-- **Equal-type envy-freeness.** A feasible assignment `x ∈ C` is equal-type envy-free if no
agent envies an agent of equal type at `x`.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Section 2.6. -/
def IsEqualTypeEnvyFree (x : I → O → ℝ) : Prop :=
  x ∈ P.feasible ∧ ∀ i j, Ω.IsEqualType i j → ¬ P.Envies x i j

-- Agents of equal type face the same personalized prices.
theorem personalizedPrice_eq_of_isEqualType {i j : I} (h : Ω.IsEqualType i j)
    (p : (I → O → ℝ) × ℝ → ℝ) (l : O) :
    Ω.personalizedPrice p i l = Ω.personalizedPrice p j l := by
  classical
  unfold personalizedPrice
  refine sum_congr rfl fun c hc => ?_
  rw [h.2 c (mem_filter.1 hc).2]

/-- **Pseudo-market equilibrium assignments are equal-type envy-free.** In a constrained
allocation problem with constraint system `Ω`, the assignment `x*` of every pseudo-market
equilibrium `(x*, p*)` is equal-type envy-free.

Source's version: Echenique, Miralles and Zhang assume that the agents' utility functions are
continuous, quasi-concave and strictly increasing.

Source: Echenique, Miralles and Zhang (American Economic Review 111, 2021), Theorem 1, third
part (Section 3), and the last paragraph of its proof (Section 9). -/
theorem isEqualTypeEnvyFree_of_isPseudoMarketEquilibrium {x : I → O → ℝ}
    {p : (I → O → ℝ) × ℝ → ℝ} (h : Ω.IsPseudoMarketEquilibrium x p) :
    Ω.IsEqualTypeEnvyFree x := by
  refine ⟨h.2.1, fun i j hij hji => ?_⟩
  obtain ⟨-, -, hopt⟩ := h.1 i
  obtain ⟨hxj, hbudget, -⟩ := h.1 j
  have hmem : x j ∈ Ω.consumptionSpace i := hij.1 ▸ hxj
  have hafford : ∑ l, Ω.personalizedPrice p i l * x j l ≤ 1 := by
    simpa only [Ω.personalizedPrice_eq_of_isEqualType hij p] using hbudget
  exact absurd (hopt (x j) hmem hafford) (not_le.2 hji)

end ConstraintSystem

end MathlibExt.GameTheory.Matching.ConstrainedPseudoMarket
