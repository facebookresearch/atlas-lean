/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage

/-! # Greedy guarantees for budgeted measurement selection

The budgeted measurement-selection problem of Ye, Paré and Sundaram recasts as the maximization
of a set function over a finite ground set under a knapsack constraint, solved by a greedy
algorithm that evaluates the objective only approximately. This module states the two
performance guarantees of that recast problem: one for an objective that is monotone and
submodular, as the source's log-determinant (D-optimal) objective is, and one for an objective
that is only monotone, as its trace (A-optimal) objective is, in general not submodular, where
the guarantee degrades through greedy submodularity ratios.

Two conditions the source carries are left out of `KnapsackSelection`, because neither the
source's proof of Theorem 5.7 nor the argument it cites for Theorem 5.4 uses them: that the
evaluated approximation vanishes on the empty selection, and that every candidate costs at
most the budget, a candidate costing more never being added.

## Main definitions

* `KnapsackSelection`: the data of the recast problem, with the approximately evaluated
  objective.
* `IsGreedyRun`: a run of the source's greedy algorithm, with the chain of partial selections
  it builds.
* `IsType1Ratio`, `IsType2Ratio`: lower bounds on the run's two greedy submodularity ratios.

## Main statements

* `greedy_submodular_bound`: the guarantee for a monotone submodular objective.
* `greedy_ratio_bound`: the guarantee through the submodularity ratios.

## References

* L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks Using
  Limited Measurements*, arXiv:2105.04750v1 (2021),
  <https://arxiv.org/abs/2105.04750v1>, whose numbering is used: Section 5.2.3 (Problem (P)),
  Algorithm 2, Definition 5.5, Theorem 5.4 and Theorem 5.7.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MeasurementSelectionGreedyWanted

open Finset

/-- **Budgeted measurement selection as a knapsack problem.** The data of the recast budgeted
measurement-selection problem: a finite ground set of candidate measurements, a positive cost
for each, a budget, the objective to maximize, and the approximation of the objective that the
algorithm actually evaluates, within `error / 2` of it everywhere.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Section 5.2.3, p. 15, which recasts the
problem as its Problem (P) with the costs of its (38) and the set function of its (39) or (42),
and p. 16, which bounds the evaluated approximation's error by half of `error`. -/
structure KnapsackSelection (M : Type*) [Fintype M] [DecidableEq M] where
  /-- The cost of each candidate measurement. -/
  cost : M → ℝ
  /-- Every candidate costs something. -/
  cost_pos : ∀ y, 0 < cost y
  /-- The budget. -/
  budget : ℝ
  /-- The objective to maximize, zero on the empty selection. -/
  objective : Finset M → ℝ
  /-- The objective vanishes on the empty selection. -/
  objective_empty : objective ∅ = 0
  /-- The evaluated approximation of the objective. -/
  approx : Finset M → ℝ
  /-- The evaluation error. -/
  error : ℝ
  /-- The evaluation error is nonnegative. -/
  error_nonneg : 0 ≤ error
  /-- The evaluation is within half the error of the objective, on every selection. -/
  approx_close : ∀ Y, |approx Y - objective Y| ≤ error / 2

namespace KnapsackSelection

variable {M : Type*} [Fintype M] [DecidableEq M] (P : KnapsackSelection M)

/-- **The cost of a measurement selection.** The cost of a selection of candidate measurements
is the sum of its measurements' costs.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Section 5.2.3, p. 15, the cost `c(Y)`
of its Problem (P). -/
def setCost (Y : Finset M) : ℝ := ∑ y ∈ Y, P.cost y

/-- **A measurement selection within the budget.** A selection of candidate measurements is
feasible when its cost stays within the budget.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Section 5.2.3, p. 15, the knapsack
constraint of its Problem (P). -/
def Feasible (Y : Finset M) : Prop := P.setCost Y ≤ P.budget

/-- **An optimal measurement selection.** A selection of candidate measurements is optimal when
it is feasible and no feasible selection has a greater objective value.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Section 5.2.3, p. 15, the optimal
solutions of its Problem (P), which its two guarantees compare their output with. -/
def IsOptimal (Y : Finset M) : Prop :=
  P.Feasible Y ∧ ∀ Z, P.Feasible Z → P.objective Z ≤ P.objective Y

/-- **The loop of the greedy measurement-selection algorithm.** Written on the order in which
the loop removes candidates: `GreedySteps order acc chain` says that, with the candidates of
`order` still to consider and `acc` the selection built so far, the loop takes the candidates
in that order — each of maximal evaluated gain per unit cost among those still to consider —
adding one to the selection exactly when it fits in the budget, and that `chain` lists the
selections held before each step and after the last.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Algorithm 2, p. 17, lines 4 to 9. -/
def GreedySteps : List M → Finset M → List (Finset M) → Prop
  | [], acc, chain => chain = [acc]
  | y :: ys, acc, chain =>
      (∀ z ∈ y :: ys,
          (P.approx (insert z acc) - P.approx acc) / P.cost z ≤
            (P.approx (insert y acc) - P.approx acc) / P.cost y) ∧
      ∃ rest, chain = acc :: rest ∧
        GreedySteps ys
          (if P.setCost (insert y acc) ≤ P.budget then insert y acc else acc) rest

/-- **A run of the greedy measurement-selection algorithm.** The algorithm takes a candidate
`best` of greatest evaluated value on its own, runs its loop over every candidate once from the
empty selection, building the chain `chain` of partial selections, and returns whichever of
`{best}` and the loop's selection has the greater evaluated value, either one when they are
equal, as its closing argmax leaves open.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Algorithm 2, p. 17, lines 3 and 10 with
the loop above. -/
def IsGreedyRun (best : M) (chain : List (Finset M)) (output : Finset M) : Prop :=
  ∃ (order : List M) (final : Finset M),
    order.Nodup ∧ (∀ y, y ∈ order) ∧
    (∀ z, P.approx {z} ≤ P.approx {best}) ∧
    P.GreedySteps order ∅ chain ∧ chain.getLast? = some final ∧
    (output = {best} ∨ output = final) ∧
    P.approx {best} ≤ P.approx output ∧ P.approx final ≤ P.approx output

/-- **A lower bound on the type-1 greedy submodularity ratio.** A `γ` for which, at every
selection of a run's chain, the gains of the single measurements of a set `A` sum to at least
`γ` times the gain of `A` taken at once.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Definition 5.5, p. 17, which defines
the ratio as the greatest such `γ`; the source says a lower bound on it suffices for its
guarantee. -/
def IsType1Ratio (chain : List (Finset M)) (γ : ℝ) : Prop :=
  ∀ A : Finset M, ∀ Y ∈ chain,
    γ * (P.objective (A ∪ Y) - P.objective Y) ≤
      ∑ y ∈ A \ Y, (P.objective (insert y Y) - P.objective Y)

/-- **A lower bound on the type-2 greedy submodularity ratio.** A `γ` for which the value of a
run's best single measurement is at least `γ` times the gain of any measurement that the budget
stops the run from adding at a selection of its chain. When the run's budget stops no
measurement, every `γ` is such a bound.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Definition 5.5, p. 17, which defines
the ratio as the greatest such `γ`; the source says a lower bound on it suffices for its
guarantee. -/
def IsType2Ratio (chain : List (Finset M)) (best : M) (γ : ℝ) : Prop :=
  ∀ Y ∈ chain, ∀ y, y ∉ Y → P.budget < P.cost y + P.setCost Y →
    γ * (P.objective (insert y Y) - P.objective Y) ≤ P.objective {best} - P.objective ∅

/-- **The least cost of a candidate measurement.** The smallest of the costs of the problem's
candidate measurements.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), the `c_min` of its Theorem 5.4,
p. 16. -/
def minCost [Nonempty M] : ℝ := univ.inf' univ_nonempty P.cost

/-- **The greatest cost of a candidate measurement.** The largest of the costs of the problem's
candidate measurements.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), the `c_max` of its Theorem 5.7,
p. 18. -/
def maxCost [Nonempty M] : ℝ := univ.sup' univ_nonempty P.cost

end KnapsackSelection

variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

/-- **Greedy guarantee for a monotone submodular objective** (Ye, Paré and Sundaram,
Theorem 5.4). Let `P` be a budgeted measurement-selection problem recast as the source's
Problem (P), whose objective `f` is monotone nondecreasing and submodular. Then the output
$\mathcal Y^g$ of any run of the source's Algorithm 2 on `P` satisfies

$$f(\mathcal Y^g) \ \ge\ \tfrac12 (1 - e^{-1}) f(\mathcal Y^\star)
  - \Bigl(\frac{B}{c_{\min}} + \frac32\Bigr)\varepsilon,$$

where $\mathcal Y^\star$ is an optimal selection, $B$ the budget, $c_{\min}$ the least cost of a
candidate measurement, and $\varepsilon$ the evaluation error of the approximation the run uses.
The source's own objective of this kind is the log-determinant criterion of its (42),
$f_{Pd}(\mathcal Y) = \ln\det(F_p + H(\mathcal Y)) - \ln\det F_p$, which it argues is monotone
nondecreasing and submodular.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Theorem 5.4, p. 16, stated there for
that objective. The source does not prove it: it says the bound follows by the arguments for
Theorem 1 of Krause and Guestrin's note on budgeted submodular maximization, and omits the
details. -/
public theorem_wanted greedy_submodular_bound
    (P : KnapsackSelection M) (best : M) (chain : List (Finset M)) (output optimal : Finset M)
    (hmono : Monotone P.objective)
    (hsub : Cslib.Algorithms.Lean.MaxNTimesCoverage.IsSubmodular P.objective)
    (hrun : P.IsGreedyRun best chain output) (hopt : P.IsOptimal optimal) :
    (1 - Real.exp (-1)) / 2 * P.objective optimal -
        (P.budget / P.minCost + 3 / 2) * P.error ≤ P.objective output

/-- **Greedy guarantee through the submodularity ratios** (Ye, Paré and Sundaram, Theorem 5.7).
Let `P` be a budgeted measurement-selection problem recast as the source's Problem (P), whose
objective `f` is monotone nondecreasing, and let $\gamma_1, \gamma_2 \ge 0$ be lower bounds on
the two greedy submodularity ratios of a run of the source's Algorithm 2 on `P`
(Definition 5.5). Then that run's output $\mathcal Y^g$ satisfies

$$f(\mathcal Y^g) \ \ge\ \frac{\min\{\gamma_2, 1\}}{2}(1 - e^{-\gamma_1})
  f(\mathcal Y^\star) - \Bigl(\frac{B + c_{\max}}{c_{\min}} + 1\Bigr)\varepsilon,$$

where $\mathcal Y^\star$ is an optimal selection, $B$ the budget, $c_{\min}$ and $c_{\max}$ the
least and greatest costs of a candidate measurement, and $\varepsilon$ the evaluation error of
the approximation the run uses. The source's own objective of this kind is the trace criterion
of its (39), in the closed form of its (41)
$f_{Pa}(\mathcal Y) = \operatorname{tr}(F_p^{-1})
- \operatorname{tr}((F_p + H(\mathcal Y))^{-1})$, which it argues is monotone nondecreasing and
says is in general not submodular.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, arXiv:2105.04750v1 (2021), Theorem 5.7, p. 18, stated and proved
there for that objective and for the ratios themselves, which the source says lower bounds may
replace. -/
public theorem_wanted greedy_ratio_bound
    (P : KnapsackSelection M) (best : M) (chain : List (Finset M)) (output optimal : Finset M)
    (γ₁ γ₂ : ℝ) (hmono : Monotone P.objective)
    (hγ₁ : P.IsType1Ratio chain γ₁) (hγ₁0 : 0 ≤ γ₁)
    (hγ₂ : P.IsType2Ratio chain best γ₂) (hγ₂0 : 0 ≤ γ₂)
    (hrun : P.IsGreedyRun best chain output) (hopt : P.IsOptimal optimal) :
    min γ₂ 1 / 2 * (1 - Real.exp (-γ₁)) * P.objective optimal -
        ((P.budget + P.maxCost) / P.minCost + 1) * P.error ≤ P.objective output

end WantedExt.Biology.Epidemiology.MeasurementSelectionGreedyWanted
