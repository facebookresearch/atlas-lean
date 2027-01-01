/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import MathlibExt.GameTheory.Matching.RandomAssignment
public import MathlibExt.GameTheory.Matching.TwoSidedMatching

/-!
# Random assignment on the acceptable domain

Each agent ranks every object above being unassigned. A deterministic assignment is a partial
bijection `μ : M.Agent ≃. M.Object`: the inverse records the unique recipient of each allocated
object. At agent `i`, `μ i = none` denotes `i`'s own outside option, so several agents may remain
unassigned. A lottery retains the joint draw for ex post efficiency. Stochastic comparisons use
only its marginals, including the probability of the outside option.

## References

* [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
  (§2 and §4, Definition 1)][basteck2025efficiency] (not read; unverified)
-/

@[expose] public noncomputable section

namespace MathlibExt.GameTheory.Matching.AcceptableAssignment

open Convexity MathlibExt.Order RandomAssignment RuralHospitals

/-- The finite sets of agents and objects have equal cardinality, at least three.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
structure Market where
  /-- The agents. -/
  Agent : Type*
  /-- The objects. -/
  Object : Type*
  [agents : Fintype Agent]
  [objects : Fintype Object]
  card_eq : Fintype.card Agent = Fintype.card Object
  three_le : 3 ≤ Fintype.card Agent

attribute [instance] Market.agents Market.objects

/-- A strict total ranking in which every object precedes the outside option `none`.
The weak ranking allows equality as well as strict preference.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
abbrev Preference (M : Market) := {r : StrictTotalOrder (Option M.Object) // IsCompleteList r}

/-- A profile gives each agent a ranking on the acceptable domain.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
abbrev Profile (M : Market) := M.Agent → Preference M

/-- A random assignment is a probability distribution on partial bijections from agents to
objects. Its weights are nonnegative real numbers with sum one.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
abbrev Lottery (M : Market) := StdSimplex ℝ (M.Agent ≃. M.Object)

/-- A mechanism chooses a lottery for each acceptable profile.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
abbrev Mechanism (M : Market) := Profile M → Lottery M

variable {M : Market}

/-- Efficiency of `μ` at `R` excludes another assignment that weakly improves every agent's
outcome and strictly improves at least one.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
def IsEfficient (R : Profile M) (μ : M.Agent ≃. M.Object) : Prop :=
  ¬ ∃ ν : M.Agent ≃. M.Object, (∀ i, ν i = μ i ∨ (R i).val.lt (ν i) (μ i)) ∧
    ∃ j, (R j).val.lt (ν j) (μ j)

/-- The row of probabilities for agent `i`, obtained by projecting the joint lottery onto
`i`'s outcome. The entry at `none` is the probability of remaining unassigned.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
def marginal (p : Lottery M) (i : M.Agent) : Option M.Object → ℝ :=
  (p.map fun μ => μ i).weights

/-- A lottery is ex post efficient at `R` when every assignment of positive weight is efficient
at that profile.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
def IsExPostEfficientAt (R : Profile M) (p : Lottery M) : Prop :=
  ∀ μ ∈ p.weights.support, IsEfficient R μ

/-- At `R`, `p` stochastically dominates `q` if, for each agent and every cutoff (including
`none`), the probability of an outcome ranked at least as high is no smaller under `p`.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
def DominatesAt (R : Profile M) (p q : Lottery M) : Prop :=
  ∀ i, StochDominates (R i).val (marginal p i) (marginal q i)

/-- A mechanism is ex post efficient if its lottery is ex post efficient at every profile.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
def IsExPostEfficient (f : Mechanism M) : Prop :=
  ∀ R, IsExPostEfficientAt R (f R)

variable [DecidableEq M.Agent]

/-- Strategy-proofness compares the truthful marginal with the marginal after any unilateral
acceptable report, requiring stochastic dominance in the agent's true ranking.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
def IsStrategyProof (f : Mechanism M) : Prop :=
  ∀ (R : Profile M) (i : M.Agent) (r : Preference M),
    StochDominates (R i).val (marginal (f R) i) (marginal (f (Function.update R i r)) i)

/-- `f` sd-dominates `g` if its lottery stochastically dominates `g`'s at every profile and
some agent's marginal differs at some profile. A difference in correlations alone does not count.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§2)][basteck2025efficiency] (not read; unverified) -/
def SDDominates (f g : Mechanism M) : Prop :=
  (∀ R, DominatesAt R (f R) (g R)) ∧ ∃ R i, marginal (f R) i ≠ marginal (g R) i

/-- Bounded invariance keeps every agent's probability of object `x` fixed when one agent
changes reports but preserves both the set of outcomes ranked at least as high as `x` and the
ranking on that set. The cutoff `x` must be an object, not the outside option.

Source: [C. Basteck and L. Ehlers, *On (constrained) efficiency of strategy-proof random assignment*
(§4, Definition 1)][basteck2025efficiency] (not read; unverified) -/
def IsBoundedlyInvariant (f : Mechanism M) : Prop :=
  ∀ (R : Profile M) (i : M.Agent) (r : Preference M) (x : M.Object),
    upperContour r.val (some x) = upperContour (R i).val (some x) →
    (∀ a ∈ upperContour (R i).val (some x), ∀ b ∈ upperContour (R i).val (some x),
      r.val.lt a b ↔ (R i).val.lt a b) →
    ∀ j, marginal (f R) j (some x) = marginal (f (Function.update R i r)) j (some x)

end MathlibExt.GameTheory.Matching.AcceptableAssignment
