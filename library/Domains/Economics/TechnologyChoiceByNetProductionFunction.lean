/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Technology choice by a net production function

This file defines, for a net production function of factor supplies and technologies, the
equilibrium technologies and equilibrium selections, the price of a factor, and three notions of
bias of technology toward that factor: absolute bias of a technology coordinate, and weak and
strong absolute equilibrium bias of a selection.

## Main definitions

* `TechnologyChoiceData.ofNetProductionFunction`: these notions, for any feasible sets and any net
  production function.
* `technologyChoiceByNetProductionFunction`: these notions, with their defining conditions.

## Implementation notes

The declarations use the namespace
`WantedExt.Economics.TechnologyChoiceByNetProductionFunctionWanted`, so their full names match the
wanted statement's page. The auxiliary declarations have no docstrings: the docstring of
`technologyChoiceByNetProductionFunction` describes them. That definition keeps the four
hypotheses of its statement, the source's assumptions on the feasible sets and on the net
production function. Its construction, `TechnologyChoiceData.ofNetProductionFunction`, does not
need them.

## References

* [D. Acemoglu, *Equilibrium bias of technology*][acemoglu2007bias]
-/

@[expose] public section

namespace WantedExt.Economics.TechnologyChoiceByNetProductionFunctionWanted

open scoped BigOperators

structure TechnologyChoiceData (N K : ℕ) where
  IsEquilibriumTechnology : ℝ → (Fin N → ℝ) → (Fin K → ℝ) → Prop
  IsEquilibriumSelection : (ℝ → (Fin N → ℝ) → (Fin K → ℝ)) → Prop
  factorPrice : ℝ → (Fin N → ℝ) → (Fin K → ℝ) → ℝ
  IsAbsolutelyBiased : ℝ → (Fin N → ℝ) → (Fin K → ℝ) → Fin K → Prop
  HasWeakAbsoluteEquilibriumBias :
    (ℝ → (Fin N → ℝ) → (Fin K → ℝ)) → ℝ → (Fin N → ℝ) → Prop
  HasStrongAbsoluteEquilibriumBias :
    (ℝ → (Fin N → ℝ) → (Fin K → ℝ)) → ℝ → (Fin N → ℝ) → Prop

noncomputable def technologyPartial {N K : ℕ}
    (w : ℝ → (Fin N → ℝ) → (Fin K → ℝ) → ℝ)
    (Z : ℝ) (L : Fin N → ℝ) (θ : Fin K → ℝ) (j : Fin K) : ℝ :=
  deriv (fun t => w Z L (Function.update θ j t)) (θ j)

noncomputable def equilibriumTechnologyEffect {N K : ℕ}
    (w : ℝ → (Fin N → ℝ) → (Fin K → ℝ) → ℝ)
    (θstar : ℝ → (Fin N → ℝ) → (Fin K → ℝ))
    (Z : ℝ) (L : Fin N → ℝ) : ℝ :=
  ∑ j : Fin K, technologyPartial w Z L (θstar Z L) j *
    deriv (fun z => θstar z L j) Z

-- The docstring of `technologyChoiceByNetProductionFunction` describes these declarations.
attribute [nolint docBlame] TechnologyChoiceData TechnologyChoiceData.IsEquilibriumTechnology
  TechnologyChoiceData.IsEquilibriumSelection TechnologyChoiceData.factorPrice
  TechnologyChoiceData.IsAbsolutelyBiased TechnologyChoiceData.HasWeakAbsoluteEquilibriumBias
  TechnologyChoiceData.HasStrongAbsoluteEquilibriumBias technologyPartial
  equilibriumTechnologyEffect

/-- **Technology choice by an arbitrary net production function.** Let $N$ and $K$ be natural
numbers, let $\mathcal Z \subseteq \mathbb R$, $\mathcal L \subseteq \mathbb R^N$ and
$\Theta \subseteq \mathbb R^K$ be sets of supplies of a factor $Z$, of supplies of $N$ other
factors and of technologies, and let $F(Z, L, \theta)$ be a real function on
$\mathbb R \times \mathbb R^N \times \mathbb R^K$. These are the following notions, where every
derivative is an ordinary derivative of $F$ or of a selection on the whole space, and a derivative
that does not exist is taken to be $0$. So the price of $Z$ is $0$ where $F$ is not differentiable
in $Z$, and an increase in $\theta_j$ counts as absolutely biased toward $Z$ at a feasible point
where $\partial w_Z/\partial\theta_j$ does not exist.

- An equilibrium technology at $(Z, L)$ is a $\theta \in \Theta$, with $Z \in \mathcal Z$ and
  $L \in \mathcal L$, that maximizes $F(Z, L, \cdot)$ over $\Theta$. An equilibrium selection is a
  function $\theta^*$ of $(Z, L)$ whose value is an equilibrium technology at every
  $(Z, L) \in \mathcal Z \times \mathcal L$.
- The price of $Z$ is its marginal product $w_Z(Z, L, \theta) = \partial F/\partial Z$.
- At $(Z, L, \theta)$ with $Z \in \mathcal Z$, $L \in \mathcal L$ and $\theta \in \Theta$, an
  increase in coordinate $j$ of the technology is absolutely biased toward $Z$ when
  $\partial w_Z/\partial\theta_j \ge 0$, the derivative varying only that coordinate.
- An equilibrium selection $\theta^*$ has weak absolute equilibrium bias at
  $(Z, L) \in \mathcal Z \times \mathcal L$ when every $\theta^*_j$ is differentiable in $Z$ at
  $Z$ and the effect $E = \sum_j (\partial w_Z/\partial\theta_j)(\partial\theta^*_j/\partial Z)$
  of the change in technology, with $\theta = \theta^*(Z, L)$, is nonnegative.
- It has strong absolute equilibrium bias at $(Z, L) \in \mathcal Z \times \mathcal L$ when every
  $\theta^*_j$ is differentiable in $Z$ at $Z$ and $Z \mapsto w_Z(Z, L, \theta^*(Z, L))$ has, at
  $Z$, the derivative $\partial w_Z/\partial Z + E$, with $\partial w_Z/\partial Z$ taken at
  $\theta = \theta^*(Z, L)$, and this derivative is positive.

No condition is imposed on the sets or on $F$.

Source: introduced here, for the technology choice of [D. Acemoglu, *Equilibrium bias of
technology* (§2.1, pp. 1376–1377; §4, p. 1393; §5, p. 1399)][acemoglu2007bias], which is stated
there for nonnegative factor supplies, a convex compact set of technologies in $\mathbb R^K$ with
$K \ge 1$, and a net production function that is twice continuously differentiable in
$(Z, \theta)$. -/
noncomputable def TechnologyChoiceData.ofNetProductionFunction {N K : ℕ} (Zset : Set ℝ)
    (Lset : Set (Fin N → ℝ)) (Theta : Set (Fin K → ℝ))
    (F : ℝ → (Fin N → ℝ) → (Fin K → ℝ) → ℝ) : TechnologyChoiceData N K where
  IsEquilibriumTechnology Z L θ := Z ∈ Zset ∧ L ∈ Lset ∧ θ ∈ Theta ∧ IsMaxOn (F Z L) Theta θ
  IsEquilibriumSelection θstar := ∀ Z ∈ Zset, ∀ L ∈ Lset,
    Z ∈ Zset ∧ L ∈ Lset ∧ θstar Z L ∈ Theta ∧ IsMaxOn (F Z L) Theta (θstar Z L)
  factorPrice Z L θ := deriv (fun z => F z L θ) Z
  IsAbsolutelyBiased Z L θ j := Z ∈ Zset ∧ L ∈ Lset ∧ θ ∈ Theta ∧
    0 ≤ technologyPartial (fun Z L θ => deriv (fun z => F z L θ) Z) Z L θ j
  HasWeakAbsoluteEquilibriumBias θstar Z L :=
    (∀ Z ∈ Zset, ∀ L ∈ Lset,
      Z ∈ Zset ∧ L ∈ Lset ∧ θstar Z L ∈ Theta ∧ IsMaxOn (F Z L) Theta (θstar Z L)) ∧
    Z ∈ Zset ∧ L ∈ Lset ∧
    (∀ j : Fin K, DifferentiableAt ℝ (fun z => θstar z L j) Z) ∧
    0 ≤ equilibriumTechnologyEffect (fun Z L θ => deriv (fun z => F z L θ) Z) θstar Z L
  HasStrongAbsoluteEquilibriumBias θstar Z L :=
    (∀ Z ∈ Zset, ∀ L ∈ Lset,
      Z ∈ Zset ∧ L ∈ Lset ∧ θstar Z L ∈ Theta ∧ IsMaxOn (F Z L) Theta (θstar Z L)) ∧
    Z ∈ Zset ∧ L ∈ Lset ∧
    (∀ j : Fin K, DifferentiableAt ℝ (fun z => θstar z L j) Z) ∧
    let total := deriv (fun z => deriv (fun z' => F z' L (θstar Z L)) z) Z +
      equilibriumTechnologyEffect (fun Z L θ => deriv (fun z => F z L θ) Z) θstar Z L
    HasDerivAt (fun z => deriv (fun z' => F z' L (θstar z L)) z) total Z ∧ 0 < total

-- The value is `TechnologyChoiceData.ofNetProductionFunction`, which needs none of the hypotheses.
set_option linter.unusedVariables false in
/-- **Technology choice by a net production function.**
Let `Zset ⊆ ℝ₊`, `Lset ⊆ ℝ₊^N` and convex `Theta ⊆ ℝ^K` be the feasible
factor supplies and technologies. `F Z L θ` is output net of technology costs.
We fix an ambient real-valued extension of `F`, twice continuously differentiable
in `(Z, θ)` at every feasible point for each feasible `L`; no regularity in `L`
is required. All derivatives are ordinary ambient derivatives of the fixed
extensions, including at boundary points. `Fin N` and `Fin K` correspond to
the page's coordinates `1, …, N` and `1, …, K`.

The specified data have these exact defining conditions:
* `IsEquilibriumTechnology Z L θ` means `Z ∈ Zset`, `L ∈ Lset`, `θ ∈ Theta`
  and `F Z L η ≤ F Z L θ` for every `η ∈ Theta`.
* `IsEquilibriumSelection θstar` means this equilibrium condition holds at
  `θstar Z L` for every feasible pair `(Z, L)`. The selection is supplied as
  an ambient function; no existence, uniqueness or differentiability is asserted.
* `factorPrice Z L θ = ∂F/∂Z = deriv (fun z => F z L θ) Z`.
* At feasible `(Z, L, θ)`, coordinate `j` is absolutely biased toward `Z`
  exactly when `∂factorPrice/∂θ_j ≥ 0`, with the coordinate varied by `Function.update`.
* For an equilibrium selection at feasible `(Z, L)`, when every
  `∂θstar_j/∂Z` exists, weak absolute equilibrium bias means
  `∑ j, (∂factorPrice/∂θ_j) * (∂θstar_j/∂Z) ≥ 0`, evaluated at `θstar Z L`.
* Under the same selection and derivative conditions, strong absolute equilibrium
  bias means the actual derivative of `z ↦ factorPrice z L (θstar z L)` is
  `∂factorPrice/∂Z + ∑ j, (∂factorPrice/∂θ_j) * (∂θstar_j/∂Z)` and is strictly
  positive. `HasDerivAt` certifies this chain-rule value as the total derivative.
The bias inequalities classify the selection; they are not universal conclusions
about net production functions. No diminishing-returns or nonnegative-price
assumption is imposed.

Source: D. Acemoglu, "Equilibrium bias of technology", Econometrica
75(5):1371–1409, 2007, https://doi.org/10.1111/j.1468-0262.2007.00797.x,
Section 2.1 (Economy D and net production function (4)), Definitions 8, 9 and 12. -/
@[nolint unusedArguments]
noncomputable def technologyChoiceByNetProductionFunction
    (N K : ℕ) (Zset : Set ℝ) (Lset : Set (Fin N → ℝ))
    (Theta : Set (Fin K → ℝ))
    (hZ : ∀ Z ∈ Zset, 0 ≤ Z)
    (hL : ∀ L ∈ Lset, ∀ i, 0 ≤ L i)
    (hTheta : Convex ℝ Theta)
    (F : ℝ → (Fin N → ℝ) → (Fin K → ℝ) → ℝ)
    (hF : ∀ L ∈ Lset, ∀ Z ∈ Zset, ∀ θ ∈ Theta,
      ContDiffAt ℝ 2 (fun p : ℝ × (Fin K → ℝ) => F p.1 L p.2) (Z, θ)) :
    { data : TechnologyChoiceData N K //
      (∀ Z L θ, data.IsEquilibriumTechnology Z L θ ↔
        Z ∈ Zset ∧ L ∈ Lset ∧ θ ∈ Theta ∧ IsMaxOn (F Z L) Theta θ) ∧
      (∀ θstar, data.IsEquilibriumSelection θstar ↔
        ∀ Z ∈ Zset, ∀ L ∈ Lset, data.IsEquilibriumTechnology Z L (θstar Z L)) ∧
      (∀ Z L θ, data.factorPrice Z L θ = deriv (fun z => F z L θ) Z) ∧
      (∀ Z L θ j, data.IsAbsolutelyBiased Z L θ j ↔
        Z ∈ Zset ∧ L ∈ Lset ∧ θ ∈ Theta ∧
        0 ≤ technologyPartial data.factorPrice Z L θ j) ∧
      (∀ θstar Z L, data.HasWeakAbsoluteEquilibriumBias θstar Z L ↔
        data.IsEquilibriumSelection θstar ∧ Z ∈ Zset ∧ L ∈ Lset ∧
        (∀ j : Fin K, DifferentiableAt ℝ (fun z => θstar z L j) Z) ∧
        0 ≤ equilibriumTechnologyEffect data.factorPrice θstar Z L) ∧
      (∀ θstar Z L, data.HasStrongAbsoluteEquilibriumBias θstar Z L ↔
        data.IsEquilibriumSelection θstar ∧ Z ∈ Zset ∧ L ∈ Lset ∧
        (∀ j : Fin K, DifferentiableAt ℝ (fun z => θstar z L j) Z) ∧
        let total := deriv (fun z => data.factorPrice z L (θstar Z L)) Z +
          equilibriumTechnologyEffect data.factorPrice θstar Z L
        HasDerivAt (fun z => data.factorPrice z L (θstar z L)) total Z ∧ 0 < total) } :=
  ⟨TechnologyChoiceData.ofNetProductionFunction Zset Lset Theta F, fun _ _ _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl⟩

end WantedExt.Economics.TechnologyChoiceByNetProductionFunctionWanted
