/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Order.Filter.Extr

/-!
# Constrained allocation flux balance analysis

Flux balance analysis looks for steady-state fluxes of a metabolic network within flux bounds.
Constrained allocation flux balance analysis adds one linear constraint, which says how the
proteome is shared out: the carbon intake flux, the absolute values of the fluxes of the enzymes
counted and the growth rate, each with its weight, add up to the proteome fraction available to
the growth-dependent sectors. Among the steady-state fluxes that meet the bounds and this
constraint, it maximizes the flux of the biomass reaction, which is the growth rate.

## Main definitions

* `cafbaOptimalFluxes`: the feasible fluxes with the largest biomass flux, for all real bounds and
  weights and every set of reactions counted in the enzyme sum.
* `constrainedAllocationFluxBalance`: the same set for the source's setting, together with the
  identification of the allocation constraint with the sum rule for the proteome sectors.

## Implementation notes

`constrainedAllocationFluxBalance` is derived from `cafbaOptimalFluxes`. Its hypotheses on the
bounds, the weights and the classification of the reactions stay because the statement fixes them,
although the construction needs none of them. The hypothesis on `φmax` gives the sum rule.

## References

* [M. Mori, T. Hwa, O. C. Martin, A. De Martino and E. Marinari, *Constrained Allocation Flux
  Balance Analysis* (Model, pp. 3–6; Materials and Methods, pp. 19–20)][mori2016constrained]
-/

@[expose] public section

namespace WantedExt.Biology.ConstrainedAllocationFluxBalanceWanted

open MathlibExt.Biology.Dynamics.SystemsBiology (fbaFeasible)

/-- **Optimal fluxes of constrained allocation flux balance analysis.** Let $S$ be the
stoichiometric matrix of a metabolic network with $m$ metabolites and $n$ reactions, let
$\ell, u \in \mathbb{R}^n$ be flux bounds, let $\beta$ and $\gamma$ be the biomass reaction and
the carbon intake reaction, let $E$ be a set of reactions, and let
$w_C, w_R, \phi_{\max} \in \mathbb{R}$ and $w \in \mathbb{R}^n$. A flux vector
$v \in \mathbb{R}^n$ is feasible when $S v = 0$, $\ell \le v \le u$ componentwise,
$v_\gamma \ge 0$ and $w_C v_\gamma + \sum_{i \in E} w_i |v_i| + w_R v_\beta = \phi_{\max}$. The set
consists of the feasible flux vectors whose biomass flux $v_\beta$ is at least that of every
feasible flux vector. It is
defined for all real bounds and weights and every set $E$; it is empty when no flux vector is
feasible or when the biomass flux has no largest value on the feasible set.

Source: introduced here. For bounds with $\ell \le u$, nonnegative weights, and $E$ the
enzyme-catalysed reactions other than transports, exchanges, carbon intake pathways, carbon
intake, biomass and ATP maintenance, it is the set of solutions of the optimization problem of
[M. Mori, T. Hwa, O. C. Martin, A. De Martino and E. Marinari, *Constrained Allocation Flux
Balance Analysis* (Model, Eq. (12), p. 6; Materials and Methods, Eqs. (15)–(17) and the paragraph
after them, pp. 19–20)][mori2016constrained]. -/
def cafbaOptimalFluxes {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → ℝ)
    (biomass carbon : Fin n) (E : Finset (Fin n)) (wC wR : ℝ) (w : Fin n → ℝ) (φmax : ℝ) :
    Set (Fin n → ℝ) :=
  let feasible : Set (Fin n → ℝ) :=
    {v | v ∈ fbaFeasible S ℓ u 0 ∧ 0 ≤ v carbon ∧
      wC * v carbon + ∑ i ∈ E, w i * |v i| + wR * v biomass = φmax}
  {v | v ∈ feasible ∧ IsMaxOn (fun v : Fin n → ℝ => v biomass) feasible v}

-- The statement fixes the hypotheses `cafbaOptimalFluxes` does not use; `hφmax` gives the sum rule.
set_option linter.unusedVariables false in
/-- The constrained allocation flux balance analysis (CAFBA) problem on a finite metabolic
network with real flux bounds: maximize the biomass flux over steady-state fluxes with
nonnegative carbon intake and proteome allocation
`wC * v carbon + ∑ i ∈ E, w i * |v i| + wR * v biomass = φmax`.
The supplied reaction classification makes `E` exactly the enzyme-catalysed reactions
excluding transports, exchanges, carbon intake pathways, carbon intake, biomass and ATP
maintenance. Carbon, ribosomal and enzyme weights are nonnegative; enzymatic fluxes may
be reversible.

The requested set contains exactly the feasible maximizers and may be empty. Its
specification also identifies the allocation equality with the sector sum rule
`φC + φE + φR + φQ = 1`, where each growth-dependent sector is its baseline plus the
corresponding increment and `φmax = 1 - φQ - φC₀ - φE₀ - φR₀`.

Source: M. Mori, T. Hwa, O. C. Martin, A. De Martino and E. Marinari,
"Constrained allocation flux balance analysis", PLOS Computational Biology 12 (2016),
e1004913, https://doi.org/10.1371/journal.pcbi.1004913, Model, Eqs. (1)–(3), (5)–(6),
(8)–(9), (11)–(12); Materials and Methods, "Optimization problem", Eqs. (15)–(20)
and the description of reactions entering the enzyme sum. -/
@[nolint unusedArguments]
public def constrainedAllocationFluxBalance (m n : ℕ)
    (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → ℝ) (hBounds : ℓ ≤ u)
    (biomass carbon atpMaintenance : Fin n)
    (enzymeCatalysed transports exchanges carbonPathways E : Finset (Fin n))
    (hE : ∀ i, i ∈ E ↔ i ∈ enzymeCatalysed ∧ i ∉ transports ∧ i ∉ exchanges ∧
      i ∉ carbonPathways ∧ i ≠ carbon ∧ i ≠ biomass ∧ i ≠ atpMaintenance)
    (wC wR : ℝ) (w : Fin n → ℝ)
    (hwC : 0 ≤ wC) (hwR : 0 ≤ wR) (hw : ∀ i ∈ E, 0 ≤ w i)
    (φQ φC₀ φE₀ φR₀ φmax : ℝ)
    (hφmax : φmax = 1 - φQ - φC₀ - φE₀ - φR₀) :
    let ΔφC := fun v : Fin n → ℝ => wC * v carbon
    let ΔφE := fun v : Fin n → ℝ => ∑ i ∈ E, w i * |v i|
    let ΔφR := fun v : Fin n → ℝ => wR * v biomass
    let feasible : Set (Fin n → ℝ) :=
      {v | v ∈ fbaFeasible S ℓ u 0 ∧ 0 ≤ v carbon ∧
        ΔφC v + ΔφE v + ΔφR v = φmax}
    {optimalFluxes : Set (Fin n → ℝ) //
      (∀ v, v ∈ optimalFluxes ↔ v ∈ feasible ∧
        IsMaxOn (fun v : Fin n → ℝ => v biomass) feasible v) ∧
      (∀ v : Fin n → ℝ, ΔφC v + ΔφE v + ΔφR v = φmax ↔
        (φC₀ + ΔφC v) + (φE₀ + ΔφE v) + (φR₀ + ΔφR v) + φQ = 1)} :=
  ⟨cafbaOptimalFluxes S ℓ u biomass carbon E wC wR w φmax, fun _ => Iff.rfl,
    fun _ => ⟨fun h => by linarith, fun h => by linarith⟩⟩

end WantedExt.Biology.ConstrainedAllocationFluxBalanceWanted
