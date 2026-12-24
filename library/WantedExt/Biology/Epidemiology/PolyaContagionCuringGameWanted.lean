/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.SaddlePoint

/-!
# Minimax curing game on the Pólya network contagion process

Harrington, Alajaji and Gharesifard model contagion on a network by Pólya urns. Node `i` of a
graph `G` holds an urn with `R i ≥ 0` red balls (infection) and `B i ≥ 0` black balls (health),
and its *super urn* pools the urns of its closed neighbourhood `N'ᵢ = {i} ∪ Nᵢ`. At each time
every node draws, independently given the past, from its own super urn, red with the conditional
probability `S_{i,n-1}`, the red proportion of that super urn after the previous draws; a red
draw at node `j` at time `t` adds `Δr t j ≥ 0` red balls to urn `j`, a black draw `Δb t j ≥ 0`
black balls. The network exposure is `S̃ₙ = (1/N) ∑ᵢ S_{i,n}`.

A draw history is a function `z : ℕ → V → Bool`, with `z t j` true when node `j` draws red at
time `t`. Along `z`, `superUrnFraction` is `S_{i,n}` and `networkExposure` is `S̃ₙ`. The
conditional law of the time-`(n + 1)` draw depends on the first `n` draws alone, and not on the
time-`(n + 1)` additions, so the conditional expectation `E[S̃_{n+1} | Fₙ]` is the average of the
time-`(n + 1)` network exposure over the draw outcomes `w : V → Bool`, weighted by `drawProb`;
`expectedExposure` is that average, as a function of the curing parameters
`x = (Δ_{b,i}(n + 1))ᵢ` and the infection parameters `y = (Δ_{r,i}(n + 1))ᵢ`.

## Main statements

* `convexOn_expectedExposure` and `concaveOn_expectedExposure`: the expected network exposure is
  convex in the curing parameters and concave in the infection parameters.
* `exists_isSaddlePointOn_expectedExposure`: the zero-sum game in which the curer minimizes and
  the infector maximizes the expected network exposure over the budget sets has a Nash
  equilibrium, one of which spends both budgets in full.

Source: Greg Harrington, Fady Alajaji and Bahman Gharesifard, "Initialization and Curing
Policies for Pólya Contagion Networks", SIAM Journal on Control and Optimization 60 (2022),
S170-S195, https://doi.org/10.1137/20m1358803, published version of the preprint
arXiv:2008.01782; the locators below, Section 2, Proposition 2 and Theorem 3, are those of the
preprint. The source takes the graph connected; its results here do not need connectedness, so
no statement below assumes it.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PolyaContagionCuringGameWanted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed neighbourhood `N'ᵢ = {i} ∪ Nᵢ` of node `i` in the contact graph `G`. -/
def closedNeighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) : Finset V :=
  insert i (G.neighborFinset i)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The red balls in urn `j` after `n` draws, along the draw history `z`: the initial `R j` plus
the `Δr t j` added at each time `t ∈ {1, …, n}` at which node `j` drew red. -/
def redBalls (R : V → ℝ) (Δr : ℕ → V → ℝ) (z : ℕ → V → Bool) (j : V) (n : ℕ) : ℝ :=
  R j + ∑ t ∈ Finset.Icc 1 n, if z t j then Δr t j else 0

/-- The black balls in urn `j` after `n` draws, along the draw history `z`: the initial `B j`
plus the `Δb t j` added at each time `t ∈ {1, …, n}` at which node `j` drew black. -/
def blackBalls (B : V → ℝ) (Δb : ℕ → V → ℝ) (z : ℕ → V → Bool) (j : V) (n : ℕ) : ℝ :=
  B j + ∑ t ∈ Finset.Icc 1 n, if z t j then 0 else Δb t j

/-- `X_{j,n}`, the balls in urn `j` after `n` draws, red and black together. -/
def urnSize (R B : V → ℝ) (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool) (j : V) (n : ℕ) : ℝ :=
  redBalls R Δr z j n + blackBalls B Δb z j n

/-- `S_{i,n}`, the red proportion of node `i`'s super urn after `n` draws: the red balls of the
urns of `N'ᵢ` over all the balls of those urns. -/
noncomputable def superUrnFraction (R B : V → ℝ) (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool) (i : V)
    (n : ℕ) : ℝ :=
  (∑ j ∈ closedNeighborFinset G i, redBalls R Δr z j n) /
    (∑ j ∈ closedNeighborFinset G i, urnSize R B Δr Δb z j n)

/-- `S̃ₙ = (1/N) ∑ᵢ S_{i,n}`, the network exposure after `n` draws, with `N` the number of
nodes. -/
noncomputable def networkExposure (R B : V → ℝ) (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool) (n : ℕ) :
    ℝ :=
  (∑ i, superUrnFraction G R B Δr Δb z i n) / (Fintype.card V : ℝ)

/-- The conditional probability of the time-`(n + 1)` draw outcome `w`, given the first `n`
draws: the nodes draw independently, node `i` drawing red with probability `S_{i,n}`. -/
noncomputable def drawProb (R B : V → ℝ) (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool) (n : ℕ)
    (w : V → Bool) : ℝ :=
  ∏ i, if w i then superUrnFraction G R B Δr Δb z i n
    else 1 - superUrnFraction G R B Δr Δb z i n

/-- `E[S̃_{n+1} | Fₙ]`, the expected network exposure after the time-`(n + 1)` draw, as a
function of the curing parameters `x = (Δ_{b,i}(n + 1))ᵢ` and the infection parameters
`y = (Δ_{r,i}(n + 1))ᵢ`: the average, over the time-`(n + 1)` draw outcomes `w` weighted by
their conditional probabilities, of the network exposure after `n + 1` draws of the process
whose time-`(n + 1)` additions are `x` and `y` and whose time-`(n + 1)` draw is `w`. The
conditional law of that draw does not depend on `x` and `y`. -/
noncomputable def expectedExposure (R B : V → ℝ) (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool) (n : ℕ)
    (x y : V → ℝ) : ℝ :=
  ∑ w : V → Bool, drawProb G R B Δr Δb z n w *
    networkExposure G R B (Function.update Δr (n + 1) y) (Function.update Δb (n + 1) x)
      (Function.update z (n + 1) w) (n + 1)

/-- The allocations within the budget `b`: the nonnegative vectors whose entries sum to at most
`b`. -/
def budgetSet (b : ℝ) : Set (V → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ b}

/-- **The expected network exposure is convex in the curing parameters** (Harrington, Alajaji
and Gharesifard, Proposition 2). Let the initial counts `R` and `B` and every addition `Δr` and
`Δb` be nonnegative, and let each super urn `N'ᵢ` hold at least one ball to begin with. Then,
for any time `n`, any draw history `z` and any fixed infection parameters `y ≥ 0`, the
conditional expectation `E[S̃_{n+1} | Fₙ]` is a convex function of the curing parameters `x` on
`ℝ_{≥0}^V`.

Source: Harrington, Alajaji and Gharesifard, Proposition 2. -/
theorem_wanted convexOn_expectedExposure (R B : V → ℝ) (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool)
    (n : ℕ) (hR : ∀ i, 0 ≤ R i) (hB : ∀ i, 0 ≤ B i) (hΔr : ∀ t i, 0 ≤ Δr t i)
    (hΔb : ∀ t i, 0 ≤ Δb t i)
    (hurn : ∀ i, 0 < ∑ j ∈ closedNeighborFinset G i, (R j + B j))
    (y : V → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ConvexOn ℝ {x : V → ℝ | ∀ i, 0 ≤ x i} fun x => expectedExposure G R B Δr Δb z n x y

/-- **The expected network exposure is concave in the infection parameters** (Harrington,
Alajaji and Gharesifard, Proposition 2). Let the initial counts `R` and `B` and every addition
`Δr` and `Δb` be nonnegative, and let each super urn `N'ᵢ` hold at least one ball to begin
with. Then, for any time `n`, any draw history `z` and any fixed curing parameters `x ≥ 0`, the
conditional expectation `E[S̃_{n+1} | Fₙ]` is a concave function of the infection parameters `y`
on `ℝ_{≥0}^V`.

Source: Harrington, Alajaji and Gharesifard, Proposition 2. -/
theorem_wanted concaveOn_expectedExposure (R B : V → ℝ) (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool)
    (n : ℕ) (hR : ∀ i, 0 ≤ R i) (hB : ∀ i, 0 ≤ B i) (hΔr : ∀ t i, 0 ≤ Δr t i)
    (hΔb : ∀ t i, 0 ≤ Δb t i)
    (hurn : ∀ i, 0 < ∑ j ∈ closedNeighborFinset G i, (R j + B j))
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ConcaveOn ℝ {y : V → ℝ | ∀ i, 0 ≤ y i} fun y => expectedExposure G R B Δr Δb z n x y

/-- **Nash equilibrium of the minimax curing game** (Harrington, Alajaji and Gharesifard,
Theorem 3). Let the network have at least one node, let the initial counts `R` and `B` and
every addition `Δr` and `Δb` be nonnegative, and let each super urn `N'ᵢ` hold at least one
ball to begin with. Fix a time `n`, a draw history `z` and budgets
`blackBudget, redBudget > 0`. In the two-player zero-sum game in which the curer minimizes and
the infector maximizes `E[S̃_{n+1} | Fₙ]` over the budget sets of curing and of infection
parameters, a Nash equilibrium, that is a saddle point, exists, and some equilibrium spends
both budgets in full. The second claim needs the node: over an empty network no allocation
sums to a positive budget.

The source states that the equilibrium policy spends both budgets, that is for every
equilibrium; the statement here claims it for some equilibrium, since a degenerate network, one
whose urns are all red, has the whole budget rectangle as its equilibria.

Source: Harrington, Alajaji and Gharesifard, Theorem 3. -/
theorem_wanted exists_isSaddlePointOn_expectedExposure [Nonempty V] (R B : V → ℝ)
    (Δr Δb : ℕ → V → ℝ) (z : ℕ → V → Bool) (n : ℕ) (hR : ∀ i, 0 ≤ R i) (hB : ∀ i, 0 ≤ B i)
    (hΔr : ∀ t i, 0 ≤ Δr t i) (hΔb : ∀ t i, 0 ≤ Δb t i)
    (hurn : ∀ i, 0 < ∑ j ∈ closedNeighborFinset G i, (R j + B j))
    (blackBudget redBudget : ℝ) (hblack : 0 < blackBudget) (hred : 0 < redBudget) :
    (∃ x ∈ budgetSet blackBudget, ∃ y ∈ budgetSet redBudget,
        IsSaddlePointOn (budgetSet blackBudget) (budgetSet redBudget)
          (expectedExposure G R B Δr Δb z n) x y) ∧
      ∃ x ∈ budgetSet blackBudget, ∃ y ∈ budgetSet redBudget,
        IsSaddlePointOn (budgetSet blackBudget) (budgetSet redBudget)
            (expectedExposure G R B Δr Δb z n) x y ∧
          ∑ i, x i = blackBudget ∧ ∑ i, y i = redBudget

end WantedExt.Biology.Epidemiology.PolyaContagionCuringGameWanted
