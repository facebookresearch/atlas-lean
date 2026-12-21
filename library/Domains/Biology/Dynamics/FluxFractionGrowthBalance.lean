/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr

/-!
# Flux-fraction formulation of growth balance analysis

Growth balance analysis describes a cell in balanced exponential growth by a mass-fraction matrix
`M` (internal reactants by reactions), turnover times `τ` of the reactions, which depend on the
reactant concentrations and an environment `x`, and a fixed total density `ρ`. Dividing fluxes by
`μ * ρ` and concentrations by `ρ` gives flux fractions and biomass fractions, in which the growth
rate is an explicit function of the flux fractions.

## Main definitions

* `columnSums`: the column sums of the mass-fraction matrix.
* `IsBalancedGrowthState`: balanced growth states of the density-constrained model.
* `biomassFractions`, `fluxFractions`, `fractionTurnover`, `feasibleFluxFractions` and
  `growthFunction`: the quantities of the flux-fraction formulation.
* `fluxFractionFormulation`: these quantities, the domain of the growth function and the
  maximizer predicate of growth maximization over feasible flux fractions, for arbitrary data.
* `fluxFractionFormulationOfGrowthBalanceAnalysis`: the same construction, taking the model's
  hypotheses as arguments (positive density; protein made only by the ribosome, which is not a
  transport; zero column sums for the ribosome and the enzymes and nonzero ones for the
  transports; nonzero turnover times); it uses none of them.

## Implementation notes

Real division is totalized: biomass fractions vanish when `ρ = 0`, flux fractions when
`μ * ρ = 0`, and the growth function where its denominator vanishes. The specification fixes the
growth function only on its domain.
-/

@[expose] public section

namespace WantedExt.Biology.FluxFractionGrowthBalanceWanted

open Matrix
open scoped BigOperators

/-- **Column sums of a real matrix.** For a matrix `M` whose row index is finite,
$\mathrm{columnSums}(M)_j=\sum_i M_{ij}$ is the sum of column `j` (for a mass fraction matrix, the
net mass gained by reaction `j`). -/
noncomputable def columnSums {I J : Type*} [Fintype I] (M : Matrix I J ℝ) : J → ℝ :=
  fun j => ∑ i, M i j

/-- **Biomass fractions.** For concentrations $c$ and total density $\rho$,
$\mathrm{biomassFractions}(\rho,c)_i=c_i/\rho$: the concentration of reactant `i` divided by the
total density `ρ` (real division, so $0$ when $\rho=0$). -/
noncomputable def biomassFractions {I : Type*} (ρ : ℝ) (c : I → ℝ) : I → ℝ :=
  fun i => c i / ρ

/-- **Flux fractions.** For fluxes $v$, growth rate $\mu$ and density $\rho$,
$\mathrm{fluxFractions}(\mu,\rho,v)_j=v_j/(\mu\rho)$: each flux divided by the net growth $\mu\rho$
(real division, so $0$ when $\mu\rho=0$). -/
noncomputable def fluxFractions {J : Type*} (μ ρ : ℝ) (v : J → ℝ) : J → ℝ :=
  fun j => v j / (μ * ρ)

/-- **Turnover times as functions of flux fractions.** For a mass fraction matrix $M$, a
turnover-time function $\tau$ and density $\rho$,
$\mathrm{fractionTurnover}(M,\tau,\rho,x,f)=\tau(\rho\,(Mf),x)$: the turnover times at the
concentrations $\rho\,(Mf)$ reconstructed from the flux fractions `f`, in the environment `x`. -/
noncomputable def fractionTurnover {I J X : Type*} [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (ρ : ℝ) (x : X)
    (f : J → ℝ) : J → ℝ :=
  τ (ρ • (M *ᵥ f)) x

/-- **Balanced growth state of a density-constrained model.** For a mass fraction matrix $M$, a
turnover-time function $\tau$ with domain $D$, the protein row $a$, density $\rho$ and environment
$x$, $(c,p,v)$ is a balanced growth state at growth rate `μ` when $D(c,x)$ (turnover times defined
at `c`), $0<\mu$, $Mv=\mu c$ (mass conservation), $p=v\odot\tau(c,x)$ (reaction kinetics),
$c_a=\sum_j p_j$ (total protein in row `a`), $\rho=\sum_i c_i$ (constant density), $0\le c$ and
$0\le p$. Vector products and inequalities are entrywise. -/
def IsBalancedGrowthState {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (a : I) (ρ : ℝ) (x : X) (μ : ℝ) (c : I → ℝ) (p v : J → ℝ) : Prop :=
  D c x ∧ 0 < μ ∧ M *ᵥ v = μ • c ∧ p = v * τ c x ∧
    c a = ∑ j, p j ∧ ρ = ∑ i, c i ∧ 0 ≤ c ∧ 0 ≤ p

/-- **Feasible flux fractions.** For a mass fraction matrix $M$, a turnover-time function $\tau$
with domain $D$, density $\rho$ and environment $x$: the flux fractions `f` with $D(\rho\,(Mf),x)$
(turnover times defined), $\mathrm{columnSums}(M)\cdot f=1$,
$0\le f\odot\mathrm{fractionTurnover}(M,\tau,\rho,x,f)$ and $0\le Mf$; products and inequalities are
entrywise. -/
def feasibleFluxFractions {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (ρ : ℝ) (x : X) : Set (J → ℝ) :=
  {f | D (ρ • (M *ᵥ f)) x ∧ columnSums M ⬝ᵥ f = 1 ∧
    0 ≤ f * fractionTurnover M τ ρ x f ∧ 0 ≤ M *ᵥ f}

/-- **Growth function of flux fractions.** For a mass fraction matrix $M$, a turnover-time function
$\tau$, the protein row $a$, the ribosome $r$, density $\rho$, environment $x$ and flux fractions
$f$, $\mathrm{growthFunction}(M,\tau,a,r,\rho,x,f)$ is
$M_{ar}f_r/(f\cdot\mathrm{fractionTurnover}(M,\tau,\rho,x,f))$; real division gives $0$ where the
denominator vanishes. -/
noncomputable def growthFunction {I J X : Type*} [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (a : I) (r : J)
    (ρ : ℝ) (x : X) (f : J → ℝ) : ℝ :=
  M a r * f r / (f ⬝ᵥ fractionTurnover M τ ρ x f)

/-- **Flux-fraction formulation of growth balance analysis for arbitrary data.** Let $I$ and
$J$ be finite types (internal reactants and reactions) and $X$ a type (environments). Let $M$ be
a real $I\times J$ matrix, $\tau(c,y)\in\mathbb R^J$ turnover times depending on concentrations
$c\in\mathbb R^I$ and an environment $y\in X$, $D(c,y)$ a condition on $c$ and $y$ (where the
turnover times are defined), $a\in I$ (the protein row), $r\in J$ (the ribosome), $\rho$ a real
number (the density) and $x\in X$ a fixed environment; no condition is imposed on these data.
Write $Mf$ for the matrix-vector product, $u\cdot w=\sum_ju_jw_j$ for the dot product, $u\odot w$
for the entrywise product, $\gamma_j=\sum_iM_{ij}$ for the column sums of $M$, and
$\tau(f)=\tau(\rho\,Mf,x)$ for flux fractions $f\in\mathbb R^J$; vector inequalities are
entrywise, and division is real division with $t/0=0$. The construction consists of:

- the predicate on growth rates $\mu\in\mathbb R$, concentrations $c\in\mathbb R^I$, protein
  concentrations $p\in\mathbb R^J$ and fluxes $v\in\mathbb R^J$ given by $D(c,x)$, $0<\mu$,
  $Mv=\mu c$, $p=v\odot\tau(c,x)$, $c_a=\sum_jp_j$, $\rho=\sum_ic_i$, $c\ge0$ and $p\ge0$
  (balanced growth states);
- the biomass fractions $c\mapsto c/\rho$ and the flux fractions $(\mu,v)\mapsto v/(\mu\rho)$;
- the turnover times $f\mapsto\tau(f)$;
- the growth domain $\{f : D(\rho\,Mf,x)\text{ and }f\cdot\tau(f)\ne0\}$;
- the growth function, equal to $\mu(f)=M_{ar}f_r/(f\cdot\tau(f))$ on the growth domain;
- the feasible set
  $\{f : D(\rho\,Mf,x),\ \gamma\cdot f=1,\ f\odot\tau(f)\ge0\text{ and }Mf\ge0\}$;
- the maximizer predicate: $f$ is feasible and in the growth domain, and $\mu(g)\le\mu(f)$ for
  every feasible $g$ in the growth domain;

together with the proof that its components are as described.

Source: H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher, PLoS Comput. Biol. 19 (2023),
e1011156, Results, "Growth modeling", Eqs. (3)–(8), and "A reformulation in terms of flux
fractions f", Eqs. (9), (10), (12), (16) and (18)–(21) (not read; unverified). Derived here: the
construction for arbitrary data, with no condition on $\rho$, $M$ or $\tau$ and with $t/0=0$, and
the domain condition $D$. -/
noncomputable def fluxFractionFormulation {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (a : I) (r : J) (ρ : ℝ) (x : X) :
    Σ state : ℝ → (I → ℝ) → (J → ℝ) → (J → ℝ) → Prop,
    Σ biomass : (I → ℝ) → I → ℝ,
    Σ flux : ℝ → (J → ℝ) → J → ℝ,
    Σ turnover : (J → ℝ) → J → ℝ,
    Σ growthDomain : Set (J → ℝ),
    Σ growth : (J → ℝ) → ℝ,
    Σ feasible : Set (J → ℝ),
    {maximizer : (J → ℝ) → Prop //
      state = IsBalancedGrowthState M τ D a ρ x ∧
      biomass = biomassFractions ρ ∧
      flux = (fun μ v => fluxFractions μ ρ v) ∧
      turnover = fractionTurnover M τ ρ x ∧
      growthDomain = {f | D (ρ • (M *ᵥ f)) x ∧ f ⬝ᵥ turnover f ≠ 0} ∧
      (∀ f, f ∈ growthDomain → growth f = growthFunction M τ a r ρ x f) ∧
      feasible = feasibleFluxFractions M τ D ρ x ∧
      (∀ f, maximizer f ↔ f ∈ feasible ∩ growthDomain ∧
        IsMaxOn growth (feasible ∩ growthDomain) f)} :=
  ⟨IsBalancedGrowthState M τ D a ρ x, biomassFractions ρ, fun μ v => fluxFractions μ ρ v,
    fractionTurnover M τ ρ x, {f | D (ρ • (M *ᵥ f)) x ∧ f ⬝ᵥ fractionTurnover M τ ρ x f ≠ 0},
    growthFunction M τ a r ρ x, feasibleFluxFractions M τ D ρ x,
    fun f => f ∈ feasibleFluxFractions M τ D ρ x ∩
        {f | D (ρ • (M *ᵥ f)) x ∧ f ⬝ᵥ fractionTurnover M τ ρ x f ≠ 0} ∧
      IsMaxOn (growthFunction M τ a r ρ x) (feasibleFluxFractions M τ D ρ x ∩
        {f | D (ρ • (M *ᵥ f)) x ∧ f ⬝ᵥ fractionTurnover M τ ρ x f ≠ 0}) f,
    rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, fun _ => Iff.rfl⟩

-- The construction uses none of `hρ`, `hprotein`, `hribosome`, `hr_not_transport`, `hγr`,
-- `hγe`, `hγs` and `hτ`: it is `fluxFractionFormulation` at the same data.
set_option linter.unusedVariables false in
/-- The flux-fraction formulation of growth balance analysis for a finite network at fixed
environment `x` and positive density `ρ`. It specifies density-constrained balanced states,
the biomass fractions `b = c / ρ`, the flux fractions `f = v / (μ * ρ)`, turnover times
`τ(f) = τ(ρ • (M *ᵥ f), x)`, and the growth quotient
`μ(f) = M a r * f r / (f ⬝ᵥ τ(f))` on its domain. The optimization problem maximizes this
quotient subject to `columnSums M ⬝ᵥ f = 1`, `f * τ(f) ≥ 0`, and `M *ᵥ f ≥ 0`.

The reactants other than `a` are metabolites. Reactions are transports in `transport`,
the single ribosome `r ∉ transport`, and enzymes outside both. Only the ribosome produces
protein: `M a j = 0` for `j ≠ r` and `0 < M a r`. The column sums `columnSums M j` are `0`
for `r` and for every enzyme and nonzero for every transport (the source's Eq. (2)).
`D` is the common domain of the turnover
times, which are nonzero there. Finite index types encode the finite reaction network;
`a` and `r` ensure nonempty index types. Fraction maps use totalized real division outside
positive balanced states. The growth function is specified only where turnover times are
defined and its denominator is nonzero. The maximizer predicate includes feasibility and
membership in this domain; no existence or uniqueness of a maximizer is asserted.

Source: H. Dourado, W. Liebermeister, O. Ebenhöh and M. J. Lercher,
"Mathematical properties of optimal fluxes in cellular reaction networks at balanced growth",
PLoS Computational Biology 19 (2023), e1011156, https://doi.org/10.1371/journal.pcbi.1011156,
Results, "Growth modeling", Eqs. (2)–(8), and "A reformulation in terms of flux fractions f",
Eqs. (9)–(21). -/
@[nolint unusedArguments]
noncomputable def fluxFractionFormulationOfGrowthBalanceAnalysis
    {I J X : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (τ : (I → ℝ) → X → J → ℝ) (D : (I → ℝ) → X → Prop)
    (a : I) (r : J) (transport : Set J) (ρ : ℝ) (x : X)
    (hρ : 0 < ρ) (hprotein : ∀ j, j ≠ r → M a j = 0) (hribosome : 0 < M a r)
    (hr_not_transport : r ∉ transport) (hγr : columnSums M r = 0)
    (hγe : ∀ j, j ≠ r → j ∉ transport → columnSums M j = 0)
    (hγs : ∀ j ∈ transport, columnSums M j ≠ 0)
    (hτ : ∀ c, D c x → ∀ j, τ c x j ≠ 0) :
    Σ state : ℝ → (I → ℝ) → (J → ℝ) → (J → ℝ) → Prop,
    Σ biomass : (I → ℝ) → I → ℝ,
    Σ flux : ℝ → (J → ℝ) → J → ℝ,
    Σ turnover : (J → ℝ) → J → ℝ,
    Σ growthDomain : Set (J → ℝ),
    Σ growth : (J → ℝ) → ℝ,
    Σ feasible : Set (J → ℝ),
    {maximizer : (J → ℝ) → Prop //
      state = IsBalancedGrowthState M τ D a ρ x ∧
      biomass = biomassFractions ρ ∧
      flux = (fun μ v => fluxFractions μ ρ v) ∧
      turnover = fractionTurnover M τ ρ x ∧
      growthDomain = {f | D (ρ • (M *ᵥ f)) x ∧ f ⬝ᵥ turnover f ≠ 0} ∧
      (∀ f, f ∈ growthDomain → growth f = growthFunction M τ a r ρ x f) ∧
      feasible = feasibleFluxFractions M τ D ρ x ∧
      (∀ f, maximizer f ↔ f ∈ feasible ∩ growthDomain ∧
        IsMaxOn growth (feasible ∩ growthDomain) f)} :=
  fluxFractionFormulation M τ D a r ρ x

end WantedExt.Biology.FluxFractionGrowthBalanceWanted
