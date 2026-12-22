/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Producer.CostFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Distorted equilibrium in a production network

Sectors indexed by `Fin S` produce from labor and from each other's goods, a final good is made
from the sectors' outputs, and each sector pays a wedge `χ i j` on top of the price of good `j`
when it buys it. This file defines, for any such primitives, which data are an equilibrium and the
shares, elasticities and centralities derived from an equilibrium, and then realizes the wanted
specification `distortedEquilibrium` of the page from that construction.

## Main definitions

* `DistortedEquilibriumSpecification.ofPrimitives L F z Fi χ`: the equilibrium predicate and the
  derived data for arbitrary labor supply, technologies, productivities and wedges.
* `distortedEquilibrium`: the wanted specification, under the page's assumptions on the
  primitives.

## Implementation notes

The declarations keep the namespace `WantedExt.Economics.DistortedEquilibriumWanted` in which they
were stated, so their full names match the page. The construction uses none of the regularity and
sign assumptions of `distortedEquilibrium`. Those binders are kept verbatim from the wanted
statement, and the linters for unused arguments are silenced on that declaration only.
-/

@[expose] public section

namespace WantedExt.Economics.DistortedEquilibriumWanted

open scoped BigOperators

-- The prices, wage and quantities of a candidate equilibrium.
@[nolint docBlame]
structure EquilibriumData (S : ℕ) where
  P : Fin S → ℝ
  W : ℝ
  Q : Fin S → ℝ
  Li : Fin S → ℝ
  M : Matrix (Fin S) (Fin S) ℝ
  Yi : Fin S → ℝ
  Y : ℝ
  C : ℝ

attribute [nolint docBlame] EquilibriumData.P EquilibriumData.W EquilibriumData.Q
  EquilibriumData.Li EquilibriumData.M EquilibriumData.Yi EquilibriumData.Y EquilibriumData.C

-- The shares, elasticities, influence, centrality and demand shares derived from an equilibrium.
@[nolint docBlame]
structure DerivedData (S : ℕ) where
  Ω : Matrix (Fin S) (Fin S) ℝ
  ωL : Fin S → ℝ
  β : Fin S → ℝ
  γ : Fin S → ℝ
  sigma : Matrix (Fin S) (Fin S) ℝ
  σL : Fin S → ℝ
  μ : Option (Fin S → ℝ)
  ξ : Option (Fin S → ℝ)
  Ωhat : Matrix (Fin S) (Fin S) ℝ
  ωFhat : Fin S → ℝ

attribute [nolint docBlame] DerivedData.Ω DerivedData.ωL DerivedData.β DerivedData.γ
  DerivedData.sigma DerivedData.σL DerivedData.μ DerivedData.ξ DerivedData.Ωhat DerivedData.ωFhat

-- An equilibrium predicate together with the derived data of each candidate equilibrium.
@[nolint docBlame]
structure DistortedEquilibriumSpecification (S : ℕ) where
  IsEquilibrium : EquilibriumData S → Prop
  derived : EquilibriumData S → DerivedData S

attribute [nolint docBlame] DistortedEquilibriumSpecification.IsEquilibrium
  DistortedEquilibriumSpecification.derived

-- The input bundles from which sector `i` produces at least one unit.
@[nolint docBlame]
def unitRequirement {S : ℕ} (z : Fin S → ℝ)
    (Fi : Fin S → (Fin (S + 1) → ℝ) → ℝ) (i : Fin S) :
    Set (Fin (S + 1) → ℝ) :=
  {u | 0 ≤ u ∧ 1 ≤ z i * Fi i u}

-- The input prices sector `i` faces: the wage, then `(1 + χ i j) * P j` for good `j`.
@[nolint docBlame]
def shadowPrices {S : ℕ} (χ : Matrix (Fin S) (Fin S) ℝ)
    (e : EquilibriumData S) (i : Fin S) : Fin (S + 1) → ℝ :=
  Fin.cons e.W (fun j => (1 + χ i j) * e.P j)

/-- **The distorted-equilibrium specification of arbitrary primitives.** There are finitely many
sectors $i, j = 1, \dots, S$, labor supply $L$, a final-good technology $F$, sector technologies
$F_i$, productivities $z_i$ and wedges $\chi_{ij}$, with no condition on any of them. A candidate
equilibrium consists of goods prices $P_i$, a wage $W$, outputs $Q_i$, labor inputs $L_i$,
intermediate inputs $M_{ij}$ (good $j$ used by sector $i$), final uses $Y_i$, final output $Y$
and consumption $C$. Sector $i$ buys labor and goods at the shadow prices
$(W, ((1 + \chi_{ij}) P_j)_j)$.

The candidate is an equilibrium when $W > 0$ and all quantities are nonnegative;
$Y = F(Y_1, \dots, Y_S)$ and $Q_i = z_i F_i(L_i, M_{i1}, \dots, M_{iS})$; each $P_i$ is the least
cost, at sector $i$'s shadow prices, of a nonnegative bundle $u$ with $z_i F_i(u) \ge 1$, attained
by a bundle $u$ with $(L_i, M_{i1}, \dots, M_{iS}) = Q_i u$; there is a nonnegative bundle $v$
with $F(v) = 1$ and $P \cdot v = 1$ such that $P \cdot u \ge 1$ for every nonnegative $u$ with
$F(u) = 1$, and $(Y_j)_j = Y v$; $Q_j = Y_j + \sum_i M_{ij}$ and $L = \sum_i L_i$; $C = W L$;
and $\sum_i \sum_j \chi_{ij} P_j M_{ij} = Y - W L$.

The derived data of a candidate are the shares $\Omega_{ij} = P_j M_{ij} / (P_i Q_i)$,
$\omega^L_i = W L_i / (P_i Q_i)$, $\beta_j = P_j Y_j / Y$ and $\gamma_i = P_i Q_i / (W L)$; the
production elasticities $\sigma_{ij}$ and $\sigma^L_i$, the derivatives of $\log F_i$ with
respect to the logarithm of the input $M_{ij}$ or $L_i$, computed by replacing that input by $e^t$
and differentiating at its logarithm, and zero when that input is not positive; the influence vector
$\mu^{\top} = \beta^{\top} (I - \Sigma)^{-1}$, where $\Sigma = (\sigma_{ij})$, when
$\det(I - \Sigma) \ne 0$; the centrality $\xi_i = \mu_i / \gamma_i$ when influence is defined
(influence and centrality are undefined otherwise); and the demand shares
$\hat\Omega_{ij} = M_{ij} / Q_j$ and $\hat\omega^F_j = Y_j / Q_j$.

A division by zero gives zero. A derivative is zero at a point where the function is not
differentiable, and the logarithm has $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$.

Source: derived here, by restating the conditions of the page "Distorted equilibrium" without
its assumptions on the primitives. -/
noncomputable def DistortedEquilibriumSpecification.ofPrimitives {S : ℕ} (L : ℝ)
    (F : (Fin S → ℝ) → ℝ) (z : Fin S → ℝ) (Fi : Fin S → (Fin (S + 1) → ℝ) → ℝ)
    (χ : Matrix (Fin S) (Fin S) ℝ) : DistortedEquilibriumSpecification S where
  IsEquilibrium e :=
    0 < e.W ∧ 0 ≤ e.Q ∧ 0 ≤ e.Li ∧ (∀ i j, 0 ≤ e.M i j) ∧ 0 ≤ e.Yi ∧
      0 ≤ e.Y ∧ 0 ≤ e.C ∧
      e.Y = F e.Yi ∧
      (∀ i, e.Q i = z i * Fi i (Fin.cons (e.Li i) (e.M i))) ∧
      (∀ i, e.P i = MathlibExt.Economics.Producer.costFn
        (unitRequirement z Fi i) (shadowPrices χ e i) ∧
        ∃ u ∈ unitRequirement z Fi i,
          IsLeast ((fun v => shadowPrices χ e i ⬝ᵥ v) '' unitRequirement z Fi i)
            (e.P i) ∧
          shadowPrices χ e i ⬝ᵥ u = e.P i ∧
          Fin.cons (e.Li i) (e.M i) = e.Q i • u) ∧
      (∃ v : Fin S → ℝ, 0 ≤ v ∧ F v = 1 ∧ e.P ⬝ᵥ v = 1 ∧
        (∀ u : Fin S → ℝ, 0 ≤ u → F u = 1 → 1 ≤ e.P ⬝ᵥ u) ∧ e.Yi = e.Y • v) ∧
      (∀ j, e.Q j = e.Yi j + ∑ i, e.M i j) ∧
      L = ∑ i, e.Li i ∧
      e.C = e.W * L ∧
      (∑ i, ∑ j, χ i j * e.P j * e.M i j) = e.Y - e.W * L
  derived e :=
    let sigma : Matrix (Fin S) (Fin S) ℝ := fun i j => if 0 < e.M i j then
      deriv (fun t : ℝ => Real.log
        (Fi i (Fin.cons (e.Li i) (Function.update (e.M i) j (Real.exp t)))))
          (Real.log (e.M i j)) else 0
    let β : Fin S → ℝ := fun j => e.P j * e.Yi j / e.Y
    let γ : Fin S → ℝ := fun i => e.P i * e.Q i / (e.W * L)
    let μ : Option (Fin S → ℝ) := by
      classical
      exact if IsUnit (1 - sigma).det then some (Matrix.vecMul β (1 - sigma)⁻¹) else none
    { Ω := fun i j => e.P j * e.M i j / (e.P i * e.Q i)
      ωL := fun i => e.W * e.Li i / (e.P i * e.Q i)
      β := β
      γ := γ
      sigma := sigma
      σL := fun i => if 0 < e.Li i then
        deriv (fun t : ℝ => Real.log (Fi i (Fin.cons (Real.exp t) (e.M i))))
          (Real.log (e.Li i)) else 0
      μ := μ
      ξ := μ.map (fun μ i => μ i / γ i)
      Ωhat := fun i j => e.M i j / e.Q j
      ωFhat := fun j => e.Yi j / e.Q j }

-- The construction is `DistortedEquilibriumSpecification.ofPrimitives`, which uses none of the
-- regularity and sign assumptions below; they are kept verbatim from the wanted statement.
set_option linter.unusedVariables false in
/-- **Distorted equilibrium.** There are finitely many sectors, indexed by `Fin S`, and labor
supply $L > 0$. On the nonnegative orthants, final production $F$ is degree-one homogeneous,
strictly increasing in each coordinate, and concave; sector technologies $F_i$ (`Fi i`) are
degree-one homogeneous and concave. Each technology is continuous on the nonnegative orthant and
continuously differentiable on its strictly positive interior. At a boundary bundle, require
differentiability only along positive input coordinates for which a log elasticity is used. Each
sector technology is nondecreasing in every input on the nonnegative orthant. Productivities
satisfy $z_i > 0$, and distortions satisfy $\chi_{ij} \ge 0$.

An equilibrium has real prices $P$, wage $W > 0$, and nonnegative quantities, with
$Y = F(Y_1, \dots, Y_S)$ and $Q_i = z_i F_i(L_i, M_{i1}, \dots, M_{iS})$. The final-good price is
one. For each sector, $P_i$ is the attained minimum unit cost at shadow prices
$(W, ((1 + \chi_{ij}) P_j)_j)$ over nonnegative $u$ with $z_i F_i(u) \ge 1$, and actual inputs
equal $Q_i u$ for a minimizing bundle $u$. There exists a nonnegative bundle $v$ with $F(v)=1$ and
$P\cdot v=1$, such that $P\cdot u\ge1$ for every nonnegative $u$ with $F(u)=1$, and $(Y_j)_j=Yv$.
Markets clear: $Q_j = Y_j + \sum_i M_{ij}$ and $L = \sum_i L_i$. Consumption is $C = WL$, and
nonrebated distortion payments satisfy $\sum_i \sum_j \chi_{ij} P_j M_{ij} = Y - WL$.

For equilibria with every $Q_i > 0$, the derived data satisfy
$\Omega_{ij} = P_j M_{ij} / (P_i Q_i)$, $\omega^L_i = W L_i / (P_i Q_i)$, $\beta_j = P_j Y_j / Y$,
and $\gamma_i = P_i Q_i / (W L)$. Production elasticities are literal derivatives of $\log F_i$
with respect to the logarithm of the selected input, represented by replacing that input by
$e^t$ and differentiating at its logarithm. Their value at a zero input is defined to be zero.
Influence is $\mu^{\top} = \beta^{\top} (I - \Sigma)^{-1}$ when $\det(I - \Sigma) \ne 0$;
influence and centrality are `none` otherwise. Centrality is $\xi_i = \mu_i / \gamma_i$ when
influence is defined. Demand shares are $\hat\Omega_{ij} = M_{ij} / Q_j$ and
$\hat\omega^F_j = Y_j / Q_j$. All divisions use Lean's real division, including $a / 0 = 0$; no
additional positivity of prices or final output is imposed. The specification defines which data
qualify; it does not assert existence of an equilibrium for every economy.

Source: E. Liu, "Industrial policies in production networks", The Quarterly Journal of
Economics 134(4):1883–1948, 2019, https://doi.org/10.1093/qje/qjz024:
Section II, equations (2)–(5) and Definition 1 (pp. 1889–1892); Section II.C (p. 1893)
and Definition 2 (p. 1894); Section IV, the input-output demand matrix (p. 1908). Here $Y$ is
Liu's gross final output, in his benchmark with no subsidies and no public spending. -/
@[nolint unusedArguments]
public noncomputable def distortedEquilibrium
    (S : ℕ) (L : ℝ) (hL : 0 < L)
    (F : (Fin S → ℝ) → ℝ)
    (hFcont : ContinuousOn F (Set.Ici 0))
    (hFdiff : ContDiffOn ℝ 1 F {x | ∀ j, 0 < x j})
    (hFhom : ∀ t : ℝ, 0 < t → ∀ x : Fin S → ℝ, 0 ≤ x → F (t • x) = t * F x)
    (hFstrict : ∀ x : Fin S → ℝ, 0 ≤ x → ∀ j : Fin S,
      StrictMonoOn (fun t : ℝ => F (Function.update x j t)) (Set.Ici 0))
    (hFconcave : ConcaveOn ℝ (Set.Ici 0) F)
    (z : Fin S → ℝ) (hz : ∀ i, 0 < z i)
    (Fi : Fin S → (Fin (S + 1) → ℝ) → ℝ)
    (hFicont : ∀ i, ContinuousOn (Fi i) (Set.Ici 0))
    (hFidiff : ∀ i, ContDiffOn ℝ 1 (Fi i) {u | ∀ k, 0 < u k})
    (hFiline : ∀ i, ∀ u : Fin (S + 1) → ℝ, 0 ≤ u → ∀ k, 0 < u k →
      DifferentiableAt ℝ (fun t : ℝ => Fi i (Function.update u k t)) (u k))
    (hFihom : ∀ i, ∀ t : ℝ, 0 < t → ∀ u : Fin (S + 1) → ℝ,
      0 ≤ u → Fi i (t • u) = t * Fi i u)
    (hFimono : ∀ i u v, 0 ≤ u → u ≤ v → Fi i u ≤ Fi i v)
    (hFiconcave : ∀ i, ConcaveOn ℝ (Set.Ici 0) (Fi i))
    (χ : Matrix (Fin S) (Fin S) ℝ) (hχ : ∀ i j, 0 ≤ χ i j) :
    { spec : DistortedEquilibriumSpecification S //
      (∀ e : EquilibriumData S, spec.IsEquilibrium e ↔
        0 < e.W ∧ 0 ≤ e.Q ∧ 0 ≤ e.Li ∧ (∀ i j, 0 ≤ e.M i j) ∧ 0 ≤ e.Yi ∧
        0 ≤ e.Y ∧ 0 ≤ e.C ∧
        e.Y = F e.Yi ∧
        (∀ i, e.Q i = z i * Fi i (Fin.cons (e.Li i) (e.M i))) ∧
        (∀ i, e.P i = MathlibExt.Economics.Producer.costFn
          (unitRequirement z Fi i) (shadowPrices χ e i) ∧
          ∃ u ∈ unitRequirement z Fi i,
            IsLeast ((fun v => shadowPrices χ e i ⬝ᵥ v) '' unitRequirement z Fi i)
              (e.P i) ∧
            shadowPrices χ e i ⬝ᵥ u = e.P i ∧
            Fin.cons (e.Li i) (e.M i) = e.Q i • u) ∧
        (∃ v : Fin S → ℝ, 0 ≤ v ∧ F v = 1 ∧ e.P ⬝ᵥ v = 1 ∧
          (∀ u : Fin S → ℝ, 0 ≤ u → F u = 1 → 1 ≤ e.P ⬝ᵥ u) ∧ e.Yi = e.Y • v) ∧
        (∀ j, e.Q j = e.Yi j + ∑ i, e.M i j) ∧
        L = ∑ i, e.Li i ∧
        e.C = e.W * L ∧
        (∑ i, ∑ j, χ i j * e.P j * e.M i j) = e.Y - e.W * L) ∧
      (∀ e : EquilibriumData S, spec.IsEquilibrium e → (∀ i, 0 < e.Q i) →
        let d := spec.derived e
        (∀ i j, d.Ω i j = e.P j * e.M i j / (e.P i * e.Q i)) ∧
        (∀ i, d.ωL i = e.W * e.Li i / (e.P i * e.Q i)) ∧
        (∀ j, d.β j = e.P j * e.Yi j / e.Y) ∧
        (∀ i, d.γ i = e.P i * e.Q i / (e.W * L)) ∧
        (∀ i j, d.sigma i j = if 0 < e.M i j then
          deriv (fun t : ℝ => Real.log
            (Fi i (Fin.cons (e.Li i) (Function.update (e.M i) j (Real.exp t)))))
              (Real.log (e.M i j)) else 0) ∧
        (∀ i, d.σL i = if 0 < e.Li i then
          deriv (fun t : ℝ => Real.log (Fi i (Fin.cons (Real.exp t) (e.M i))))
            (Real.log (e.Li i)) else 0) ∧
        (d.μ = none ↔ ¬ IsUnit (1 - d.sigma).det) ∧
        (IsUnit (1 - d.sigma).det → d.μ = some (Matrix.vecMul d.β (1 - d.sigma)⁻¹)) ∧
        d.ξ = d.μ.map (fun μ i => μ i / d.γ i) ∧
        (∀ i j, d.Ωhat i j = e.M i j / e.Q j) ∧
        (∀ j, d.ωFhat j = e.Yi j / e.Q j)) } := by
  classical
  exact ⟨DistortedEquilibriumSpecification.ofPrimitives L F z Fi χ, fun _ => Iff.rfl,
    fun _ _ _ => ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ => rfl,
      ite_eq_right_iff.trans ⟨fun h hu => Option.some_ne_none _ (h hu), fun h hu => absurd hu h⟩,
      fun h => ite_eq_left h, rfl, fun _ _ => rfl, fun _ => rfl⟩⟩

end WantedExt.Economics.DistortedEquilibriumWanted
