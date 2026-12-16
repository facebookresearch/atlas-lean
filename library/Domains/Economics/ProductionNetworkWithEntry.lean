/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Production network with entry and its efficient allocation

The data of a production network with entry: the household's CES consumption aggregate, the
firms' output functions, the active connections of an operating vector, the feasible
allocations, and the efficient allocations, those feasible allocations that maximize
consumption among all feasible ones.

## Main definitions

* `ProductionNetworkData`: a record of these five pieces of data.
* `cesProductionNetworkWithEntry`: these data for arbitrary real parameters, each field defined
  by the formula its law states.
* `productionNetworkWithEntry`: the production network with entry of parameters satisfying the
  model's sign and range conditions; it is `cesProductionNetworkWithEntry` of the same
  parameters.

## Implementation notes

* `productionNetworkWithEntry` takes the model's sign and range hypotheses as arguments and is
  `cesProductionNetworkWithEntry` of its parameters. The structure `ProductionNetworkData` and
  its fields have no docstrings, and the documentation linter is off for them.
* Each field of `cesProductionNetworkWithEntry` is defined as the right-hand side of its law,
  so the five laws hold by `rfl` and `Iff.rfl`. The feasibility and efficiency conditions are
  defined through the output and consumption functions, as the laws state them.
* The formulas use none of the sign and range hypotheses of `productionNetworkWithEntry`,
  which belong to the model; the unused-variables linter is off for that definition.

## References

* [M. Taschereau-Dumouchel, *Cascades and fluctuations in an economy with an endogenous
  production network* (§§2–3)][taschereaudumouchel2026cascades].
-/

@[expose] public section

namespace WantedExt.Economics.ProductionNetworkWithEntryWanted

open scoped BigOperators

structure ProductionNetworkData (n : ℕ) where
  consumption : (Fin n → ℝ) → ℝ
  output : Fin n → (Fin n → ℝ) → ℝ → ℝ → ℝ
  Active : (Fin n → ℝ) → Fin n → Fin n → Prop
  Feasible : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  IsEfficient : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop

attribute [nolint docBlame] ProductionNetworkData ProductionNetworkData.consumption
  ProductionNetworkData.output ProductionNetworkData.Active ProductionNetworkData.Feasible
  ProductionNetworkData.IsEfficient

/-- **Production network with entry for arbitrary parameters.** Let $n \in \mathbb{N}$ be the
number of firms, indexed by $j \in \{0, \ldots, n - 1\}$, and let $\beta_j$, $\sigma$, $f_j$,
$\Omega_{ij}$, $\varepsilon_j$, $\alpha_j$, $A$ and $z_j$ be real numbers, with no sign or range
conditions. Division follows the convention $x/0 = 0$, and real powers are defined for all real
$x$ and $y$: $x^y = e^{y \log x}$ for $x > 0$, $0^0 = 1$, $0^y = 0$ for $y \ne 0$, and
$x^y = |x|^y \cos(\pi y)$ for $x < 0$. The record has five components. The consumption
aggregate of $c \in \mathbb{R}^n$ is

$$
C(c) = \Bigl(\sum_j \beta_j^{1/\sigma} c_j^{(\sigma - 1)/\sigma}\Bigr)^{\sigma/(\sigma - 1)}.
$$

The output of firm $j$ from the amounts $x_i$ of the goods $i$ it uses as inputs, labour $l$
and operating level $\theta_j$ is

$$
y_j = \frac{A}{\alpha_j^{\alpha_j} (1 - \alpha_j)^{1 - \alpha_j}}\, z_j\, \theta_j
  \Bigl(\sum_i \Omega_{ij}^{1/\varepsilon_j} x_i^{(\varepsilon_j - 1)/\varepsilon_j}\Bigr)^{
  \frac{\varepsilon_j}{\varepsilon_j - 1} \alpha_j} l^{1 - \alpha_j}.
$$

Under an operating vector $\theta \in \mathbb{R}^n$, the connection $(i, j)$ is active when
$\Omega_{ij} > 0$ and $\theta_i = \theta_j = 1$. An allocation $(c, x, l, \theta)$, where
$x_{ij}$ is the amount of good $i$ used by firm $j$, is feasible when $c$, $x$ and $l$ are
nonnegative, every $\theta_j$ is $0$ or $1$, $c_j + \sum_k x_{jk} \le y_j$ for every $j$, with
$y_j$ the output of firm $j$ from the inputs $(x_{ij})_i$, labour $l_j$ and operating level
$\theta_j$, and $\sum_j l_j + \sum_j \theta_j f_j \le 1$. It is efficient when it is feasible
and no feasible allocation has a larger consumption aggregate.

Source: [M. Taschereau-Dumouchel, *Cascades and fluctuations in an economy with an endogenous
production network* (§2, (1) and (2), p. 1358; §3, (3)–(5),
p. 1360)][taschereaudumouchel2026cascades], stated there for $\sigma > 1$, $\beta_j \ge 0$,
$f_j \ge 0$, $\Omega_{ij} \ge 0$ with $\sum_i \Omega_{ij} > 0$, $\varepsilon_j > 1$,
$0 < 1 - \alpha_j < 1$ and $A, z_j > 0$. -/
noncomputable def cesProductionNetworkWithEntry (n : ℕ) (β : Fin n → ℝ) (σ : ℝ) (f : Fin n → ℝ)
    (Ω : Fin n → Fin n → ℝ) (ε : Fin n → ℝ) (α : Fin n → ℝ) (A : ℝ) (z : Fin n → ℝ) :
    { data : ProductionNetworkData n //
      (∀ c : Fin n → ℝ,
        data.consumption c =
          Real.rpow (∑ j, Real.rpow (β j) (1 / σ) * Real.rpow (c j) ((σ - 1) / σ))
            (σ / (σ - 1))) ∧
      (∀ j : Fin n, ∀ x : Fin n → ℝ, ∀ l θv : ℝ,
        data.output j x l θv =
          A / (Real.rpow (α j) (α j) * Real.rpow (1 - α j) (1 - α j)) * z j * θv *
            Real.rpow
              (∑ i, Real.rpow (Ω i j) (1 / ε j) * Real.rpow (x i) ((ε j - 1) / ε j))
              (ε j / (ε j - 1) * α j) * Real.rpow l (1 - α j)) ∧
      (∀ θ : Fin n → ℝ, ∀ i j : Fin n,
        data.Active θ i j ↔ Ω i j > 0 ∧ θ i = 1 ∧ θ j = 1) ∧
      (∀ c : Fin n → ℝ, ∀ x : Fin n → Fin n → ℝ, ∀ l θ : Fin n → ℝ,
        data.Feasible c x l θ ↔
          (∀ j, 0 ≤ c j) ∧
          (∀ i j, 0 ≤ x i j) ∧
          (∀ j, 0 ≤ l j) ∧
          (∀ j, θ j = 0 ∨ θ j = 1) ∧
          (∀ j, c j + ∑ k, x j k ≤ data.output j (fun i => x i j) (l j) (θ j)) ∧
          (∑ j, l j + ∑ j, θ j * f j ≤ 1)) ∧
      (∀ c : Fin n → ℝ, ∀ x : Fin n → Fin n → ℝ, ∀ l θ : Fin n → ℝ,
        data.IsEfficient c x l θ ↔
          data.Feasible c x l θ ∧
          ∀ c' : Fin n → ℝ, ∀ x' : Fin n → Fin n → ℝ, ∀ l' θ' : Fin n → ℝ,
            data.Feasible c' x' l' θ' → data.consumption c' ≤ data.consumption c) } :=
  let consumption : (Fin n → ℝ) → ℝ := fun c =>
    Real.rpow (∑ j, Real.rpow (β j) (1 / σ) * Real.rpow (c j) ((σ - 1) / σ)) (σ / (σ - 1))
  let output : Fin n → (Fin n → ℝ) → ℝ → ℝ → ℝ := fun j x l θv =>
    A / (Real.rpow (α j) (α j) * Real.rpow (1 - α j) (1 - α j)) * z j * θv *
      Real.rpow (∑ i, Real.rpow (Ω i j) (1 / ε j) * Real.rpow (x i) ((ε j - 1) / ε j))
        (ε j / (ε j - 1) * α j) * Real.rpow l (1 - α j)
  let Feasible : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → Prop :=
    fun c x l θ =>
      (∀ j, 0 ≤ c j) ∧ (∀ i j, 0 ≤ x i j) ∧ (∀ j, 0 ≤ l j) ∧ (∀ j, θ j = 0 ∨ θ j = 1) ∧
        (∀ j, c j + ∑ k, x j k ≤ output j (fun i => x i j) (l j) (θ j)) ∧
        (∑ j, l j + ∑ j, θ j * f j ≤ 1)
  ⟨{ consumption := consumption
     output := output
     Active := fun θ i j => 0 < Ω i j ∧ θ i = 1 ∧ θ j = 1
     Feasible := Feasible
     IsEfficient := fun c x l θ =>
       Feasible c x l θ ∧ ∀ c' x' l' θ', Feasible c' x' l' θ' → consumption c' ≤ consumption c },
    fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩

-- The sign and range hypotheses belong to the model, but the formulas do not use them: the
-- construction is `cesProductionNetworkWithEntry`, which takes only the parameters. The
-- unused-variables linter is off for this reason.
set_option linter.unusedVariables false in
/-- **Production network with entry and its efficient allocation.**
Firms `Fin n` (the page's `N = {1, …, n}`), each produce a differentiated
good from labor and intermediate inputs. A representative household supplies one unit of
labor inelastically and consumes the CES aggregate
`C(c) = (∑ j, β_j ^ (1/σ) * c_j ^ ((σ-1)/σ)) ^ (σ/(σ-1))` with `σ > 1` and `β_j ≥ 0`.
Firm `j` operates (`θ_j = 1`) only by paying the fixed labor cost `f_j ≥ 0`, else `θ_j = 0`;
operating output is
`y_j = A / (α_j ^ α_j * (1 - α_j) ^ (1 - α_j)) * z_j * θ_j
  * (∑ i, Ω_ij ^ (1/ε_j) * x_ij ^ ((ε_j-1)/ε_j)) ^ (ε_j/(ε_j-1) * α_j) * l_j ^ (1 - α_j)`
with `Ω_ij ≥ 0`, `∑ i, Ω_ij > 0`, `ε_j > 1`, `0 < 1 - α_j < 1`, and `A, z_j > 0`.
The matrix `Ω` is the network of potential connections; `(i, j)` is active when `Ω_ij > 0`
and both firms operate. An allocation is efficient when it solves the planner's problem:
it maximizes `C` over `c, x, l ≥ 0` and `θ ∈ {0, 1}^n` subject to `c_j + ∑ k, x_jk ≤ y_j`
for every good and `∑ j, l_j + ∑ j, θ_j * f_j ≤ 1`. Real powers are `Real.rpow`.
No characterization of labor productivities or GDP (Lemmas 1 and 2 of the source) is stated.

Source: M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous
production network", Review of Economic Studies 93(2):1354–1392, 2026 (advance access
22 May 2025), https://doi.org/10.1093/restud/rdaf036: Section 2 (preferences (1), fixed
costs, the production function (2), potential and active connections, operating cycles) and
Section 3 (the planner's problem (3)–(5) and Lemmas 1 and 2). -/
@[nolint unusedArguments]
noncomputable def productionNetworkWithEntry
    (n : ℕ)
    (β : Fin n → ℝ) (hβ : ∀ j, 0 ≤ β j)
    (σ : ℝ) (hσ : 1 < σ)
    (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j)
    (Ω : Fin n → Fin n → ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j)
    (hΩpos : ∀ j, 0 < ∑ i, Ω i j)
    (ε : Fin n → ℝ) (hε : ∀ j, 1 < ε j)
    (α : Fin n → ℝ) (hα : ∀ j, 0 < 1 - α j ∧ 1 - α j < 1)
    (A : ℝ) (hA : 0 < A)
    (z : Fin n → ℝ) (hz : ∀ j, 0 < z j) :
    { data : ProductionNetworkData n //
      (∀ c : Fin n → ℝ,
        data.consumption c =
          Real.rpow (∑ j, Real.rpow (β j) (1 / σ) * Real.rpow (c j) ((σ - 1) / σ))
            (σ / (σ - 1))) ∧
      (∀ j : Fin n, ∀ x : Fin n → ℝ, ∀ l θv : ℝ,
        data.output j x l θv =
          A / (Real.rpow (α j) (α j) * Real.rpow (1 - α j) (1 - α j)) * z j * θv *
            Real.rpow
              (∑ i, Real.rpow (Ω i j) (1 / ε j) * Real.rpow (x i) ((ε j - 1) / ε j))
              (ε j / (ε j - 1) * α j) * Real.rpow l (1 - α j)) ∧
      (∀ θ : Fin n → ℝ, ∀ i j : Fin n,
        data.Active θ i j ↔ Ω i j > 0 ∧ θ i = 1 ∧ θ j = 1) ∧
      (∀ c : Fin n → ℝ, ∀ x : Fin n → Fin n → ℝ, ∀ l θ : Fin n → ℝ,
        data.Feasible c x l θ ↔
          (∀ j, 0 ≤ c j) ∧
          (∀ i j, 0 ≤ x i j) ∧
          (∀ j, 0 ≤ l j) ∧
          (∀ j, θ j = 0 ∨ θ j = 1) ∧
          (∀ j, c j + ∑ k, x j k ≤ data.output j (fun i => x i j) (l j) (θ j)) ∧
          (∑ j, l j + ∑ j, θ j * f j ≤ 1)) ∧
      (∀ c : Fin n → ℝ, ∀ x : Fin n → Fin n → ℝ, ∀ l θ : Fin n → ℝ,
        data.IsEfficient c x l θ ↔
          data.Feasible c x l θ ∧
          ∀ c' : Fin n → ℝ, ∀ x' : Fin n → Fin n → ℝ, ∀ l' θ' : Fin n → ℝ,
            data.Feasible c' x' l' θ' → data.consumption c' ≤ data.consumption c) } :=
  cesProductionNetworkWithEntry n β σ f Ω ε α A z

end WantedExt.Economics.ProductionNetworkWithEntryWanted
