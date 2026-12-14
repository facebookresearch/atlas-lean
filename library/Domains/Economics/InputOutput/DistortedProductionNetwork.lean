/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The production network with distortions of Bigio and La'O

An economy has a finite set `ι` of sectors and a representative household with preferences
`U(C) - V(L)`. Sector `i` has a unit mass of monopolistically competitive firms `k ∈ [0, 1]`,
producing `y_{i,k} = z_i F_i(ℓ_{i,k}, G_i(x_{i,k}))` from labor and sectoral goods, and a
competitive producer that aggregates their outputs with a CES of elasticity `θ_i`. Each firm pays
a revenue tax `τ_i`; a fraction `1 - δ_i` of the revenue is rebated to the household and the rest
is discarded as good `i`. `productionNetworkWithDistortions E` defines the equilibrium of the
economy `E` in a state `s = (z, τ, θ, δ)` and the reduced-form distortions `φ_i`, wasted
distortions `ψ_i`, net output `q_i = ψ_i y_i` and effective productivity `a_i = ψ_i z_i`.

## Implementation notes

* A technology or aggregator is a function on `κ → ℝ`, for a finite set `κ` of inputs; the labor
  and intermediate composite of `F_i` are the coordinates `0` and `1` of `Fin 2 → ℝ`. Only its
  values on the nonnegative orthant enter.
* Technologies, the consumption aggregator, `U` and `V` are continuous on the closed orthant.
  Twice continuous differentiability, and the signs of the marginal products and of their own
  derivatives, are required on the open orthant, as in `Domains.Economics.Labor.LargeFirmSorting`:
  Cobb–Douglas functions are not twice differentiable on the boundary. The Inada conditions for
  `U` and `V` are the limits of `U'` and `V'` at `0⁺` and at `∞`.
* A function of one input that is homogeneous of degree one is linear, so it has no diminishing
  marginal product. The conditions on `G_i` exclude exactly one sector; assume a nonempty
  sector set to infer at least two.
* A firm `k` of sector `i` sets its price `p'` and its inputs taking as given the CES demand
  `(p' / p_i)^{-θ_i} y_i` of the aggregator of its sector. The source says only that firms
  maximize profits.
* Allocations and prices of firms are functions on `ℝ`, of which only the values on `[0, 1]`
  enter; integrals over firms are Lebesgue integrals on `[0, 1]`, and the equilibrium requires the
  integrands to be integrable.

Helpers are undocumented, so that `productionNetworkWithDistortions` is the one documented
definition.

## References

* [S. Bigio and J. La'O, *Distortions in production networks* (§II, §III, Definition 1 and
  (7)–(8))][bigio2020distortions].
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Domains.Economics.InputOutput.DistortedProductionNetwork

-- A neoclassical function on the nonnegative orthant of `κ → ℝ`: nonnegative and continuous
-- there, homogeneous of degree one, twice continuously differentiable on the open orthant with
-- positive and diminishing marginal products there, and zero at zero.
@[nolint docBlame]
structure IsNeoclassical {κ : Type*} [Fintype κ] [DecidableEq κ] (F : (κ → ℝ) → ℝ) : Prop where
  /-- `F` is nonnegative on the nonnegative orthant. -/
  nonneg : ∀ x : κ → ℝ, (∀ j, 0 ≤ x j) → 0 ≤ F x
  /-- `F (t x) = t F x` for `t > 0` on the nonnegative orthant. -/
  homogeneous : ∀ (t : ℝ) (x : κ → ℝ), 0 < t → (∀ j, 0 ≤ x j) → F (t • x) = t * F x
  /-- `F` is continuous on the nonnegative orthant. -/
  continuousOn : ContinuousOn F {x | ∀ j, 0 ≤ x j}
  /-- `F` is twice continuously differentiable on the open orthant. -/
  contDiffOn : ContDiffOn ℝ 2 F {x | ∀ j, 0 < x j}
  /-- Each marginal product `∂F/∂x_j` is positive on the open orthant. -/
  deriv_pos : ∀ x : κ → ℝ, (∀ j, 0 < x j) → ∀ j,
    0 < deriv (fun t => F (Function.update x j t)) (x j)
  /-- Each marginal product `∂F/∂x_j` decreases in `x_j`: `∂²F/∂x_j² < 0` on the open orthant. -/
  deriv_deriv_neg : ∀ x : κ → ℝ, (∀ j, 0 < x j) → ∀ j,
    deriv (fun s => deriv (fun t => F (Function.update x j t)) s) (x j) < 0
  /-- `F 0 = 0`. -/
  map_zero : F 0 = 0

-- The primitives of the economy: the household's utility `U` of consumption and disutility `V`
-- of labor, and the technologies `F_i`, `G_i` and the consumption aggregator `C`, with the
-- conditions the source imposes on them.
@[nolint docBlame]
structure Economy (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- `U`, the household's utility of final consumption. -/
  U : ℝ → ℝ
  /-- `V`, the household's disutility of labor. -/
  V : ℝ → ℝ
  /-- `F i ![ℓ, X]`, the output per unit of productivity of a firm of sector `i` from labor `ℓ`
  and the intermediate composite `X`. -/
  F : ι → (Fin 2 → ℝ) → ℝ
  /-- `G i x`, the intermediate composite of a firm of sector `i` from its purchases `x j` of the
  sectoral goods `j`. -/
  G : ι → (ι → ℝ) → ℝ
  /-- `C c`, final consumption from the household's consumption `c i` of the sectoral goods. -/
  C : (ι → ℝ) → ℝ
  /-- `U` is nonnegative on `[0, ∞)`. -/
  U_nonneg : ∀ c, 0 ≤ c → 0 ≤ U c
  /-- `U` is continuous on `[0, ∞)`. -/
  U_continuousOn : ContinuousOn U (Ici 0)
  /-- `U` is twice continuously differentiable on `(0, ∞)`. -/
  U_contDiffOn : ContDiffOn ℝ 2 U (Ioi 0)
  /-- `U' > 0` on `(0, ∞)`. -/
  U_deriv_pos : ∀ c, 0 < c → 0 < deriv U c
  /-- `U'' < 0` on `(0, ∞)`. -/
  U_deriv_deriv_neg : ∀ c, 0 < c → deriv (deriv U) c < 0
  /-- `U' → ∞` at `0⁺`. -/
  U_tendsto_deriv_zero : Tendsto (deriv U) (𝓝[>] 0) atTop
  /-- `U' → 0` at `∞`. -/
  U_tendsto_deriv_atTop : Tendsto (deriv U) atTop (𝓝 0)
  /-- `V` is nonnegative on `[0, ∞)`. -/
  V_nonneg : ∀ l, 0 ≤ l → 0 ≤ V l
  /-- `V` is continuous on `[0, ∞)`. -/
  V_continuousOn : ContinuousOn V (Ici 0)
  /-- `V` is twice continuously differentiable on `(0, ∞)`. -/
  V_contDiffOn : ContDiffOn ℝ 2 V (Ioi 0)
  /-- `V' > 0` on `(0, ∞)`. -/
  V_deriv_pos : ∀ l, 0 < l → 0 < deriv V l
  /-- `V'' > 0` on `(0, ∞)`. -/
  V_deriv_deriv_pos : ∀ l, 0 < l → 0 < deriv (deriv V) l
  /-- `V' → 0` at `0⁺`. -/
  V_tendsto_deriv_zero : Tendsto (deriv V) (𝓝[>] 0) (𝓝 0)
  /-- `V' → ∞` at `∞`. -/
  V_tendsto_deriv_atTop : Tendsto (deriv V) atTop atTop
  /-- Each `F i` is neoclassical. -/
  F_isNeoclassical : ∀ i, IsNeoclassical (F i)
  /-- Each `G i` is neoclassical. -/
  G_isNeoclassical : ∀ i, IsNeoclassical (G i)
  /-- `C` is neoclassical. -/
  C_isNeoclassical : IsNeoclassical C

-- A state `s = (z, τ, θ, δ)`: productivities, revenue taxes, elasticities of substitution `θ_i > 1`
-- among the firms of each sector, and waste parameters `δ_i ∈ [0, 1)`.
@[nolint docBlame]
structure State (ι : Type*) where
  /-- `z i`, the productivity of sector `i`. -/
  z : ι → ℝ
  /-- `τ i`, the revenue tax of sector `i`. -/
  τ : ι → ℝ
  /-- `θ i`, the elasticity of substitution among the firms of sector `i`. -/
  θ : ι → ℝ
  /-- `δ i`, the fraction of the tax revenue of sector `i` that is discarded. -/
  δ : ι → ℝ
  /-- `θ i > 1`. -/
  one_lt_θ : ∀ i, 1 < θ i
  /-- `δ i ≥ 0`. -/
  δ_nonneg : ∀ i, 0 ≤ δ i
  /-- `δ i < 1`. -/
  δ_lt_one : ∀ i, δ i < 1

-- An allocation: for each firm `k ∈ [0, 1]` of each sector `i`, its output, labor and purchases of
-- the sectoral goods; for each sector, its output, the household's consumption and the output
-- discarded; final consumption and labor.
@[nolint docBlame]
structure Allocation (ι : Type*) where
  /-- `yk i k`, the output `y_{i,k}` of firm `k` of sector `i`. -/
  yk : ι → ℝ → ℝ
  /-- `ℓk i k`, the labor `ℓ_{i,k}` of firm `k` of sector `i`. -/
  ℓk : ι → ℝ → ℝ
  /-- `xk i k j`, the purchases `x_{ij,k}` of good `j` by firm `k` of sector `i`. -/
  xk : ι → ℝ → ι → ℝ
  /-- `y i`, the output of the sectoral good `i`. -/
  y : ι → ℝ
  /-- `c i`, the household's consumption of good `i`. -/
  c : ι → ℝ
  /-- `h i`, the output of good `i` that is discarded. -/
  h : ι → ℝ
  /-- `Cons`, final consumption `C`. -/
  Cons : ℝ
  /-- `L`, labor. -/
  L : ℝ

-- A price system: the price of each firm's good and of each sectoral good, and the wage; the final
-- good is the numeraire.
@[nolint docBlame]
structure Prices (ι : Type*) where
  /-- `pk i k`, the price `p_{i,k}` of the good of firm `k` of sector `i`. -/
  pk : ι → ℝ → ℝ
  /-- `p i`, the price of the sectoral good `i`. -/
  p : ι → ℝ
  /-- `W`, the wage. -/
  W : ℝ

-- The notions defined in the economy `E`: equilibrium, and the reduced-form distortions, wasted
-- distortions, net output and effective productivity. The record constrains nothing;
-- `productionNetworkWithDistortions` defines its entries.
@[nolint docBlame]
structure DistortionNotions (ι : Type*) [Fintype ι] where
  /-- `IsEquilibrium s P A`: the price system `P` and the allocation `A` form an equilibrium in
  the state `s`. -/
  IsEquilibrium : State ι → Prices ι → Allocation ι → Prop
  /-- `φ s i`, the reduced-form distortion of sector `i`. -/
  φ : State ι → ι → ℝ
  /-- `ψ s i`, the wasted distortion of sector `i`. -/
  ψ : State ι → ι → ℝ
  /-- `q s A i`, the net output of sector `i`. -/
  q : State ι → Allocation ι → ι → ℝ
  /-- `a s i`, the effective productivity of sector `i`. -/
  a : State ι → ι → ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The CES aggregate `(∫₀¹ f(k)^{(θ-1)/θ} dk)^{θ/(θ-1)}` of the outputs `f(k)` of a unit mass of
-- firms.
@[nolint docBlame]
noncomputable def cesAggregate (θ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ k in Icc (0 : ℝ) 1, f k ^ ((θ - 1) / θ)) ^ (θ / (θ - 1))

-- The profit `(1 - τ_i) p_{i,k} y_{i,k} - W ℓ_{i,k} - ∑_j p_j x_{ij,k}` of firm `k` of sector `i`.
@[nolint docBlame]
def firmProfit (s : State ι) (P : Prices ι) (A : Allocation ι) (i : ι) (k : ℝ) : ℝ :=
  (1 - s.τ i) * P.pk i k * A.yk i k - P.W * A.ℓk i k - ∑ j, P.p j * A.xk i k j

-- The profit `p_i y_i - ∫₀¹ p_{i,k} y_{i,k} dk` of the aggregator of sector `i`.
@[nolint docBlame]
noncomputable def aggregatorProfit (P : Prices ι) (A : Allocation ι) (i : ι) : ℝ :=
  P.p i * A.y i - ∫ k in Icc (0 : ℝ) 1, P.pk i k * A.yk i k

-- The household's income besides its wage: the profits of the firms and of the aggregators and
-- the rebate `T = ∑_i (1 - δ_i) τ_i p_i y_i` of tax revenue.
@[nolint docBlame]
noncomputable def nonwageIncome (s : State ι) (P : Prices ι) (A : Allocation ι) : ℝ :=
  ∑ i, (∫ k in Icc (0 : ℝ) 1, firmProfit s P A i k) + ∑ i, aggregatorProfit P A i +
    ∑ i, (1 - s.δ i) * s.τ i * P.p i * A.y i

-- The demand `(p' / p_i)^{-θ_i} y_i` of the aggregator of sector `i` for the good of a firm
-- charging `p'`.
@[nolint docBlame]
noncomputable def firmDemand (s : State ι) (P : Prices ι) (A : Allocation ι) (i : ι) (p' : ℝ) :
    ℝ :=
  (p' / P.p i) ^ (-s.θ i) * A.y i

/-- **Production network with distortions.** An economy has a finite set $I$ of sectors and a
representative household with preferences $U(C) - V(L)$ over final consumption $C$ and labor
$L$. The functions $U, V$ are nonnegative and continuous on $[0, \infty)$ and twice continuously
differentiable on $(0, \infty)$, with $U' > 0$, $U'' < 0$, $V' > 0$ and $V'' > 0$ there, and
satisfy the Inada conditions $U' \to \infty$ at $0^+$, $U' \to 0$ at $\infty$, $V' \to 0$ at $0^+$
and $V' \to \infty$ at $\infty$. A firm $k \in [0, 1]$ of sector $i$ produces
$y_{i,k} = z_i F_i(\ell_{i,k}, G_i(\mathbf x_{i,k}))$ from labor $\ell_{i,k}$ and purchases
$\mathbf x_{i,k} = (x_{ij,k})_j$ of the sectoral goods, and final consumption is
$C = C(c_1, \dots, c_N)$. The functions $F_i$, $G_i$ and $C$ are neoclassical: nonnegative and
continuous on the nonnegative orthant, homogeneous of degree one there, twice continuously
differentiable on the open orthant with positive marginal products $\partial F/\partial x_j > 0$ and
$\partial^2 F/\partial x_j^2 < 0$ there, and zero at zero.

A state $s = (z, \tau, \theta, \delta)$ consists of productivities $z_i$, revenue taxes $\tau_i$,
elasticities $\theta_i > 1$ and waste parameters $\delta_i \in [0, 1)$. The state does not
exclude $\delta_i\tau_i=1$: in that case $\varphi_i$ is zero by total division; the ordinary
fraction requires $\delta_i\tau_i\ne1$. With firm profits
$\pi_{i,k} = (1 - \tau_i) p_{i,k} y_{i,k} - W \ell_{i,k} - \sum_j p_j x_{ij,k}$, aggregator profits
$\pi_i = p_i y_i - \int_0^1 p_{i,k} y_{i,k}\,dk$ and the rebate
$T = \sum_i (1 - \delta_i) \tau_i p_i y_i$, a price system $(p_{i,k}, p_i, W)$ and an allocation
$(y_{i,k}, \ell_{i,k}, x_{ij,k}, y_i, c_i, h_i, C, L)$ form an *equilibrium* in the state $s$ when:

* prices are positive: $p_i > 0$, and $p_{i,k} > 0$ for $k \in [0, 1]$;
* each firm $k \in [0, 1]$ of each sector $i$ maximizes its profit: $\ell_{i,k} \ge 0$,
  $x_{ij,k} \ge 0$, $y_{i,k} = z_i F_i(\ell_{i,k}, G_i(\mathbf x_{i,k}))$ and
  $y_{i,k} = (p_{i,k}/p_i)^{-\theta_i} y_i$, and for every price $p' > 0$ and inputs
  $\ell' \ge 0$, $\mathbf x' \ge 0$ with
  $(p'/p_i)^{-\theta_i} y_i \le z_i F_i(\ell', G_i(\mathbf x'))$, the profit
  $(1 - \tau_i) p' (p'/p_i)^{-\theta_i} y_i - W \ell' - \sum_j p_j x'_j$ is at most
  $\pi_{i,k}$;
* the aggregator of each sector maximizes its profit:
  $y_i = \bigl(\int_0^1 y_{i,k}^{(\theta_i - 1)/\theta_i}\,dk\bigr)^{\theta_i/(\theta_i - 1)}$, and
  for every function $y' \ge 0$ on $[0, 1]$ with $y'^{(\theta_i - 1)/\theta_i}$ and $p_{i,k} y'$
  integrable,
  $p_i \bigl(\int_0^1 y'(k)^{(\theta_i - 1)/\theta_i}\,dk\bigr)^{\theta_i/(\theta_i - 1)} -
  \int_0^1 p_{i,k} y'(k)\,dk \le \pi_i$;
* the household optimizes subject to its budget: $c_i \ge 0$, $L \ge 0$, $C = C(c)$ and
  $\sum_i p_i c_i \le W L + \Pi$, where
  $\Pi = \sum_i \int_0^1 \pi_{i,k}\,dk + \sum_i \pi_i + T$, and
  $U(C(c')) - V(L') \le U(C) - V(L)$ for all $c' \ge 0$ and $L' \ge 0$ with
  $\sum_i p_i c'_i \le W L' + \Pi$;
* markets clear: $h_i = \delta_i \tau_i y_i$, $y_i = c_i + h_i + \sum_j \int_0^1 x_{ji,k}\,dk$ and
  $L = \sum_i \int_0^1 \ell_{i,k}\,dk$;
* the final good is the numeraire: $1$ is the least cost $\sum_i p_i c'_i$ of a bundle
  $c' \ge 0$ with $C(c') \ge 1$;
* the integrands $y_{i,k}^{(\theta_i - 1)/\theta_i}$, $p_{i,k} y_{i,k}$, $\ell_{i,k}$,
  $x_{ij,k}$ and $\pi_{i,k}$ are integrable over $k \in [0, 1]$.

The *reduced-form distortion*, *wasted distortion*, *net output* and *effective productivity* of
sector $i$ are
$$\varphi_i = \frac{\theta_i - 1}{\theta_i}\,\frac{1 - \tau_i}{1 - \delta_i\tau_i}, \qquad
\psi_i = 1 - \delta_i\tau_i, \qquad q_i = \psi_i y_i, \qquad a_i = \psi_i z_i.$$
The formula for $\varphi_i$ uses Lean’s total division: it gives zero when
$\delta_i\tau_i=1$. The ordinary fraction requires $\delta_i\tau_i\ne1$.

Source: introduced here, for the economy of [S. Bigio and J. La'O, *Distortions in production
networks* (§II.A–II.C, pp. 2194–2196; §III, Definition 1 and (7)–(8), pp. 2197–2198; §III.B,
effective productivity, p. 2201)][bigio2020distortions], which is stated there with
$\theta_i > 0$, the technologies and $U, V$ twice continuously differentiable on the nonnegative
orthant (here: continuous there and twice continuously differentiable on the open orthant), the
Inada conditions left unspecified, the firms' and aggregators' choices required only to maximize
profits, the price of the final good normalized to $1$, and no positivity or integrability
requirements. -/
noncomputable def productionNetworkWithDistortions (E : Economy ι) : DistortionNotions ι where
  IsEquilibrium s P A :=
    -- prices are positive
    (∀ i, 0 < P.p i) ∧ (∀ i, ∀ k ∈ Icc (0 : ℝ) 1, 0 < P.pk i k) ∧
    -- firms maximize profits along the demand of their aggregator
    (∀ i, ∀ k ∈ Icc (0 : ℝ) 1, 0 ≤ A.ℓk i k ∧ (∀ j, 0 ≤ A.xk i k j) ∧
      A.yk i k = s.z i * E.F i ![A.ℓk i k, E.G i (A.xk i k)] ∧
      A.yk i k = firmDemand s P A i (P.pk i k) ∧
      ∀ (p' ℓ' : ℝ) (x' : ι → ℝ), 0 < p' → 0 ≤ ℓ' → (∀ j, 0 ≤ x' j) →
        firmDemand s P A i p' ≤ s.z i * E.F i ![ℓ', E.G i x'] →
        (1 - s.τ i) * p' * firmDemand s P A i p' - P.W * ℓ' - ∑ j, P.p j * x' j ≤
          firmProfit s P A i k) ∧
    -- aggregators maximize profits
    (∀ i, A.y i = cesAggregate (s.θ i) (A.yk i) ∧
      ∀ y' : ℝ → ℝ, (∀ k ∈ Icc (0 : ℝ) 1, 0 ≤ y' k) →
        IntegrableOn (fun k => y' k ^ ((s.θ i - 1) / s.θ i)) (Icc 0 1) →
        IntegrableOn (fun k => P.pk i k * y' k) (Icc 0 1) →
        P.p i * cesAggregate (s.θ i) y' - ∫ k in Icc (0 : ℝ) 1, P.pk i k * y' k ≤
          aggregatorProfit P A i) ∧
    -- the household optimizes subject to its budget
    ((∀ i, 0 ≤ A.c i) ∧ 0 ≤ A.L ∧ A.Cons = E.C A.c ∧
      ∑ i, P.p i * A.c i ≤ P.W * A.L + nonwageIncome s P A ∧
      ∀ (c' : ι → ℝ) (L' : ℝ), (∀ i, 0 ≤ c' i) → 0 ≤ L' →
        ∑ i, P.p i * c' i ≤ P.W * L' + nonwageIncome s P A →
        E.U (E.C c') - E.V L' ≤ E.U A.Cons - E.V A.L) ∧
    -- markets clear
    (∀ i, A.h i = s.δ i * s.τ i * A.y i ∧
      A.y i = A.c i + A.h i + ∑ j, ∫ k in Icc (0 : ℝ) 1, A.xk j k i) ∧
    A.L = ∑ i, ∫ k in Icc (0 : ℝ) 1, A.ℓk i k ∧
    -- the final good is the numeraire
    IsLeast {e | ∃ c' : ι → ℝ, (∀ i, 0 ≤ c' i) ∧ 1 ≤ E.C c' ∧ e = ∑ i, P.p i * c' i} 1 ∧
    -- integrability over the firms of each sector
    (∀ i, IntegrableOn (fun k => A.yk i k ^ ((s.θ i - 1) / s.θ i)) (Icc 0 1) ∧
      IntegrableOn (fun k => P.pk i k * A.yk i k) (Icc 0 1) ∧
      IntegrableOn (A.ℓk i) (Icc 0 1) ∧ (∀ j, IntegrableOn (fun k => A.xk i k j) (Icc 0 1)) ∧
      IntegrableOn (firmProfit s P A i) (Icc 0 1))
  φ s i := (s.θ i - 1) / s.θ i * ((1 - s.τ i) / (1 - s.δ i * s.τ i))
  ψ s i := 1 - s.δ i * s.τ i
  q s A i := (1 - s.δ i * s.τ i) * A.y i
  a s i := (1 - s.δ i * s.τ i) * s.z i

end Domains.Economics.InputOutput.DistortedProductionNetwork
