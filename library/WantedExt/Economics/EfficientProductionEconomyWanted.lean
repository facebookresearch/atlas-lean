/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Filter.Extr

set_option autoImplicit false

@[expose] public section

namespace WantedExt.Economics

open scoped BigOperators NNReal

structure ProductionEconomyPrimitives (N F : ℕ) where
  supply : Fin F → ℝ≥0
  production : Fin N → (Fin F → ℝ≥0) → (Fin N → ℝ≥0) → ℝ≥0
  demand : (Fin N → ℝ≥0) → ℝ≥0

structure ProductionEconomyAllocation (N F : ℕ) where
  price : Fin N → ℝ
  wage : Fin F → ℝ
  factor : Fin N → Fin F → ℝ≥0
  intermediate : Fin N → Fin N → ℝ≥0
  grossOutput : Fin N → ℝ≥0
  consumption : Fin N → ℝ≥0
  profit : Fin N → ℝ
  aggregateOutput : ℝ
  domarWeight : Fin N → ℝ

def productionProfit {N F : ℕ} (e : ProductionEconomyPrimitives N F)
    (A p : Fin N → ℝ) (w : Fin F → ℝ) (i : Fin N)
    (inputs : (Fin F → ℝ≥0) × (Fin N → ℝ≥0)) : ℝ :=
  p i * (A i * (e.production i inputs.1 inputs.2 : ℝ)) -
    (∑ f, w f * (inputs.1 f : ℝ)) - ∑ j, p j * (inputs.2 j : ℝ)

structure CompetitiveProductionEquilibrium {N F : ℕ}
    (e : ProductionEconomyPrimitives N F) (A : Fin N → ℝ)
    (q : ProductionEconomyAllocation N F) : Prop where
  technology_pos : ∀ i, 0 < A i
  production_eq : ∀ i,
    (q.grossOutput i : ℝ) = A i * (e.production i (q.factor i) (q.intermediate i) : ℝ)
  profit_eq : ∀ i, q.profit i =
    q.price i * (q.grossOutput i : ℝ) -
      (∑ f, q.wage f * (q.factor i f : ℝ)) -
      ∑ j, q.price j * (q.intermediate i j : ℝ)
  firm_max : ∀ i,
    IsMaxOn (productionProfit e A q.price q.wage i) Set.univ
      (q.factor i, q.intermediate i)
  budget_eq : (∑ i, q.price i * (q.consumption i : ℝ)) =
    (∑ f, q.wage f * (e.supply f : ℝ)) + ∑ i, q.profit i
  household_max : IsMaxOn e.demand
    {c | (∑ i, q.price i * (c i : ℝ)) =
      (∑ f, q.wage f * (e.supply f : ℝ)) + ∑ i, q.profit i}
    q.consumption
  goods_clear : ∀ i, q.grossOutput i = (∑ j, q.intermediate j i) + q.consumption i
  factors_clear : ∀ f, e.supply f = ∑ i, q.factor i f
  aggregateOutput_eq : q.aggregateOutput = (e.demand q.consumption : ℝ)
  domarWeight_eq : ∀ i, q.domarWeight i =
    q.price i * (q.grossOutput i : ℝ) / ∑ j, q.price j * (q.consumption j : ℝ)

def equilibriumTechnologies {N F : ℕ} (e : ProductionEconomyPrimitives N F) :
    Set (Fin N → ℝ) :=
  {A | ∃ q, CompetitiveProductionEquilibrium e A q}

structure EfficientProductionEconomyData (N F : ℕ) where
  primitives : ProductionEconomyPrimitives N F
  equilibrium : {A // A ∈ equilibriumTechnologies primitives} → ProductionEconomyAllocation N F
  output : {A // A ∈ equilibriumTechnologies primitives} → ℝ
  steadyState : Fin N → ℝ

/-- **Efficient production economy with Hicks-neutral productivity** is the type of all
`E : EfficientProductionEconomyData N F` satisfying the following conditions; the wanted
datum is a type equal to this subtype. Each member supplies its own primitives and equilibrium
selection. Goods and factors are indexed by `Fin N` and `Fin F`, for arbitrary natural `N, F`,
including zero. Fixed supplies satisfy `l_f > 0`. Production functions `F_i` and the household
aggregator `D` have constant returns to scale on nonnegative inputs:
`F_i(t l, t x) = t F_i(l, x)` and `D(t c) = t D(c)` for every nonnegative `t`.

Every selected allocation is a competitive equilibrium: `A_i > 0`,
`y_i = A_i F_i(l_i, x_i)`, and firms maximize
`p_i A_i F_i(l_i, x_i) - sum_f w_f l_if - sum_j p_j x_ij` at fixed prices.
Profits equal sales less input costs. The household maximizes `D(c)` at fixed prices subject
to `sum_i p_i c_i = sum_f w_f l_f + sum_i pi_i`. Goods and factors clear:
`y_i = sum_j x_ji + c_i` and `l_f = sum_i l_if`. Aggregate output is `Y = D(c)` and Domar
weights are `lambda_i = p_i y_i / sum_j p_j c_j`. At each admitted technology vector, the selected
allocation maximises final demand over all nonnegative allocations satisfying the production
equations and the goods and factor balances.

Physical quantities, production values, and aggregator values lie in `ℝ≥0`; prices and wages are
real without additional sign restrictions. `Y(A)` equals aggregate output of a specified equilibrium
selection on exactly the technologies admitting equilibrium, without asserting existence for all
positive `A` or uniqueness. The steady-state technology vector is the all-ones vector and admits a
competitive equilibrium, so its selected output is defined. Domar weights use total real division,
hence are zero at zero nominal final expenditure; their interpretation as a fraction of nominal GDP
applies when that expenditure is nonzero.

Source: D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks:
beyond Hulten's theorem", Econometrica 87(4), 1155–1203 (2019), Section 2,
https://doi.org/10.3982/ECTA15202. The page's locators are to the September 2018 revised
working paper, pp. 6–7; published-version pagination is not specified here. -/
def_wanted efficientProductionEconomy (N F : ℕ) :
    {Economy : Type // Economy =
      {E : EfficientProductionEconomyData N F //
        (∀ f, 0 < E.primitives.supply f) ∧
        (∀ (i : Fin N) (t : ℝ≥0) (l : Fin F → ℝ≥0) (x : Fin N → ℝ≥0),
          E.primitives.production i (fun f => t * l f) (fun j => t * x j) =
            t * E.primitives.production i l x) ∧
        (∀ (t : ℝ≥0) (c : Fin N → ℝ≥0),
          E.primitives.demand (fun i => t * c i) = t * E.primitives.demand c) ∧
        (∀ A, CompetitiveProductionEquilibrium E.primitives A.val (E.equilibrium A)) ∧
        (∀ (A : {a // a ∈ equilibriumTechnologies E.primitives})
            (l : Fin N → Fin F → ℝ≥0) (x : Fin N → Fin N → ℝ≥0) (c : Fin N → ℝ≥0),
            (∀ i, A.val i * (E.primitives.production i (l i) (x i) : ℝ) =
              (((∑ j, x j i) + c i : ℝ≥0) : ℝ)) →
            (∀ f, E.primitives.supply f = ∑ i, l i f) →
            E.primitives.demand c ≤ E.primitives.demand (E.equilibrium A).consumption) ∧
        (∀ A, E.output A = (E.equilibrium A).aggregateOutput) ∧
        E.steadyState ∈ equilibriumTechnologies E.primitives ∧
        E.steadyState = fun _ => 1}}

end WantedExt.Economics
