/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Basic

/-! # Nash link-weight adaptation in the N-intertwined SIS game

In the differential game of Huang and Zhu, each node $i$ of a directed network adapts the weights
$w_{ij}(t) \in [0, a_{ij}]$ of its links to its out-neighbours $j$ during an SIS epidemic that
follows the weighted N-intertwined dynamics
$\dot p_i = (1 - p_i) \sum_{j} w_{ij} \beta_j p_j - \delta_i p_i$, and minimizes its own cost
$J_i = \int_0^T \bigl(f_i(p_i) + \sum_j g_{ij}(w_{ij} - a_{ij})\bigr)\,dt$. This file states the
weight rule that every open-loop Nash equilibrium satisfies, in terms of the costates of
Pontryagin's minimum principle.

## References

* Y. Huang and Q. Zhu, "Game-theoretic frameworks for epidemic spreading and human
  decision-making: a review", *Dynamic Games and Applications* 12 (2022), 7–48,
  https://doi.org/10.1007/s13235-022-00428-0, Section 3, Eqs. (23)–(27) and Theorem 2.
* Y. Huang and Q. Zhu, "A differential game approach to decentralized virus-resistant weight
  adaptation policy over complex networks", *IEEE Transactions on Control of Network Systems* 7
  (2020), 944–955.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.NashLinkWeightSISWanted

open MeasureTheory Set Filter

variable {N : ℕ}

/-- The right-hand side of the directed, weighted N-intertwined SIS dynamics at node $n$: with
infection probabilities $p$, link weights $w$ (`w n j` the weight of the link from $n$ to its
out-neighbour $j$), infection rates $\beta$ and recovery rates $\delta$,
$$F_n(p, w) = (1 - p_n) \sum_{j \in \mathcal N^{\mathrm{out}}_n} w_{nj}\,\beta_j\,p_j -
\delta_n\,p_n.$$

Source: Y. Huang and Q. Zhu, "Game-theoretic frameworks for epidemic spreading and human
decision-making: a review", *Dynamic Games and Applications* 12 (2022), 7–48,
https://doi.org/10.1007/s13235-022-00428-0, Eq. (23). -/
noncomputable def drift (out : Fin N → Finset (Fin N)) (β δ : Fin N → ℝ) (p : Fin N → ℝ)
    (w : Fin N → Fin N → ℝ) (n : Fin N) : ℝ :=
  (1 - p n) * ∑ j ∈ out n, w n j * β j * p j - δ n * p n

/-- The partial derivative $\partial F_n / \partial p_m$ of the drift (`drift`):
$-\sum_{j \in \mathcal N^{\mathrm{out}}_n} w_{nj}\beta_j p_j - \delta_n$ when $m = n$, plus
$(1 - p_n)\,w_{nm}\,\beta_m$ when $m$ is an out-neighbour of $n$. -/
noncomputable def driftPartial (out : Fin N → Finset (Fin N)) (β δ : Fin N → ℝ)
    (p : Fin N → ℝ) (w : Fin N → Fin N → ℝ) (n m : Fin N) : ℝ :=
  (if m = n then -(∑ j ∈ out n, w n j * β j * p j) - δ n else 0) +
    (if m ∈ out n then (1 - p n) * w n m * β m else 0)

/-- An admissible weight profile on the horizon $[0, T]$: for every node $i$ and out-neighbour
$j$ of $i$, the weight $t \mapsto w_{ij}(t)$ is measurable and takes values in $[0, a_{ij}]$ on
$[0, T]$. -/
def IsAdmissible (out : Fin N → Finset (Fin N)) (a : Fin N → Fin N → ℝ) (T : ℝ)
    (w : Fin N → Fin N → ℝ → ℝ) : Prop :=
  ∀ i, ∀ j ∈ out i, Measurable (w i j) ∧ ∀ t ∈ Icc 0 T, w i j t ∈ Icc 0 (a i j)

/-- A trajectory of the N-intertwined SIS dynamics on $[0, T]$ under the weight profile $w$,
started at $p^0$: $p$ is continuous on $[0, T]$ and
$p(t) = p^0 + \int_0^t F(p(s), w(s))\,ds$ for every $t \in [0, T]$, with $F$ the drift of
`drift`.

Source: Y. Huang and Q. Zhu, "Game-theoretic frameworks for epidemic spreading and human
decision-making: a review", *Dynamic Games and Applications* 12 (2022), 7–48,
https://doi.org/10.1007/s13235-022-00428-0, Eq. (23). -/
def IsTrajectory (out : Fin N → Finset (Fin N)) (β δ : Fin N → ℝ) (p₀ : Fin N → ℝ) (T : ℝ)
    (w : Fin N → Fin N → ℝ → ℝ) (p : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn p (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, p t = p₀ + ∫ s in (0 : ℝ)..t,
      fun n => drift out β δ (p s) (fun i j => w i j s) n

/-- The cost of node $i$:
$J_i = \int_0^T \Bigl(f_i(p_i(t)) + \sum_{j \in \mathcal N^{\mathrm{out}}_i}
g_{ij}\bigl(w_{ij}(t) - a_{ij}\bigr)\Bigr)\,dt$.

Source: Y. Huang and Q. Zhu, "Game-theoretic frameworks for epidemic spreading and human
decision-making: a review", *Dynamic Games and Applications* 12 (2022), 7–48,
https://doi.org/10.1007/s13235-022-00428-0, Eq. (24). -/
noncomputable def cost (out : Fin N → Finset (Fin N)) (a : Fin N → Fin N → ℝ)
    (f : Fin N → ℝ → ℝ) (g : Fin N → Fin N → ℝ → ℝ) (T : ℝ) (i : Fin N)
    (w : Fin N → Fin N → ℝ → ℝ) (p : ℝ → Fin N → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (f i (p t i) + ∑ j ∈ out i, g i j (w i j t - a i j))

/-- An open-loop Nash equilibrium $(p^*, w^*)$ of the $N$-person differential game: $w^*$ is
admissible (`IsAdmissible`), $p^*$ is the trajectory under $w^*$ started at $p^0$
(`IsTrajectory`), and no node $i$ can lower its cost (`cost`) by changing its own weights alone:
for every admissible profile that agrees with $w^*$ off node $i$ and every trajectory $p$ under
it, $J_i(w^*, p^*) \le J_i(w, p)$.

Source: Y. Huang and Q. Zhu, "Game-theoretic frameworks for epidemic spreading and human
decision-making: a review", *Dynamic Games and Applications* 12 (2022), 7–48,
https://doi.org/10.1007/s13235-022-00428-0, Section 3, the game defined by (23) and (24). -/
def IsNashEquilibrium (out : Fin N → Finset (Fin N)) (a : Fin N → Fin N → ℝ)
    (β δ : Fin N → ℝ) (f : Fin N → ℝ → ℝ) (g : Fin N → Fin N → ℝ → ℝ) (p₀ : Fin N → ℝ) (T : ℝ)
    (wStar : Fin N → Fin N → ℝ → ℝ) (pStar : ℝ → Fin N → ℝ) : Prop :=
  IsAdmissible out a T wStar ∧ IsTrajectory out β δ p₀ T wStar pStar ∧
    ∀ i (wi : Fin N → ℝ → ℝ) (p : ℝ → Fin N → ℝ),
      IsAdmissible out a T (Function.update wStar i wi) →
      IsTrajectory out β δ p₀ T (Function.update wStar i wi) p →
      cost out a f g T i wStar pStar ≤ cost out a f g T i (Function.update wStar i wi) p

/-- A costate of node $i$ along $(p^*, w^*)$, as in Pontryagin's minimum principle for node $i$'s
problem: $x_i : [0, T] \to \mathbb R^N$ is continuous on $[0, T]$, vanishes at $T$ and solves
the adjoint equation $\dot x_{im} = -f_i'(p^*_i)\,[m = i] -
\sum_n x_{in}\,\partial F_n / \partial p_m$ (with $\partial F_n / \partial p_m$ from
`driftPartial` at $(p^*(t), w^*(t))$), in the integral form
$$x_{im}(t) = \int_t^T \Bigl(f_i'(p^*_i(s))\,[m = i] +
\sum_n x_{in}(s)\,\frac{\partial F_n}{\partial p_m}(s)\Bigr)\,ds, \qquad t \in [0, T],$$
where $f_i'$ is the derivative of $f_i$ within $[0, 1]$. With no self-loops this is the source's
$\dot x_i = \Lambda_i x_i + \lambda_i$, $\lambda_i = -\,df_i/dp_i$.

Source: Y. Huang and Q. Zhu, "Game-theoretic frameworks for epidemic spreading and human
decision-making: a review", *Dynamic Games and Applications* 12 (2022), 7–48,
https://doi.org/10.1007/s13235-022-00428-0, Theorem 2 (the costate dynamics). -/
def IsCostate (out : Fin N → Finset (Fin N)) (β δ : Fin N → ℝ) (f : Fin N → ℝ → ℝ) (T : ℝ)
    (wStar : Fin N → Fin N → ℝ → ℝ) (pStar : ℝ → Fin N → ℝ) (i : Fin N)
    (x : ℝ → Fin N → ℝ) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ x T = 0 ∧
    ∀ t ∈ Icc 0 T, ∀ m, x t m = ∫ s in t..T,
      ((if m = i then derivWithin (f i) (Icc 0 1) (pStar s i) else 0) +
        ∑ n, x s n * driftPartial out β δ (pStar s) (fun k j => wStar k j s) n m)

/-- **Nash link-weight adaptation in the N-intertwined SIS game.** Consider a directed network on
nodes $0, \dots, N - 1$, node $i$ reaching out to the nodes of $\mathcal N^{\mathrm{out}}_i$ with
pre-epidemic weights $a_{ij} > 0$, infection rates $\beta_j > 0$, recovery rates $\delta_i > 0$, a
horizon $T > 0$ and initial infection probabilities $p^0 \in [0, 1]^N$. Each node $i$ has an
infection cost $f_i$, increasing, nonnegative and continuously differentiable on $[0, 1]$, and
deviation costs $g_{ij}$, differentiable, strictly convex, nonnegative and minimized at $0$. Let
$(p^*, w^*)$ be an open-loop Nash equilibrium (`IsNashEquilibrium`), let $x_i$ be a costate of node
$i$ along it (`IsCostate`), and set
$$\phi_{ij}(t) = x_{ii}(t)\,\bigl(1 - p^*_i(t)\bigr)\,\beta_j\,p^*_j(t).$$
Then for almost every $t \in [0, T]$ and every out-neighbour $j$ of $i$:

* if $-\phi_{ij}(t) \le g_{ij}'(-a_{ij})$, then $w^*_{ij}(t) = 0$;
* if $g_{ij}'(-a_{ij}) < -\phi_{ij}(t) < g_{ij}'(0)$, then $0 < w^*_{ij}(t) < a_{ij}$ and
  $g_{ij}'(w^*_{ij}(t) - a_{ij}) = -\phi_{ij}(t)$, that is,
  $w^*_{ij}(t) = a_{ij} + (g_{ij}')^{-1}(-\phi_{ij}(t))$;
* if $-\phi_{ij}(t) \ge g_{ij}'(0)$, then $w^*_{ij}(t) = a_{ij}$.

In particular, if $g_{ij}(y) = y^2/2$ for all $i, j$, then
$w^*_{ij}(t) = \min\{a_{ij}, \max\{0, a_{ij} - \phi_{ij}(t)\}\}$ for almost every $t$.

The bounds $p^0 \in [0, 1]^N$ and the positivity of $\beta$ and $\delta$ keep every trajectory,
under every admissible weight profile, in $[0, 1]^N$, where $f_i$ is given (the source takes
$f_i : [0, 1] \to \mathbb R_{\ge 0}$). The positivity of $T$ and $a$, the monotonicity and
nonnegativity of $f_i$, and the nonnegativity and minimum at $0$ of $g_{ij}$ are the model's
assumptions; the weight rule does not use them (their names start with `_`). The source's $f_i$
is differentiable; the statement asks for a continuous derivative, the regularity under which
the minimum principle is applied.

Source: Y. Huang and Q. Zhu, "Game-theoretic frameworks for epidemic spreading and human
decision-making: a review", *Dynamic Games and Applications* 12 (2022), 7–48,
https://doi.org/10.1007/s13235-022-00428-0, Section 3, Eqs. (23)–(24), Theorem 2 with Eq. (26),
and Eq. (27). The middle cases of (26) and (27) print $(g_{ij}')(-\phi_{ij})$ and $-\phi_{ij}$ for
$a_{ij} + (g_{ij}')^{-1}(-\phi_{ij})$ and $a_{ij} - \phi_{ij}$; (23) writes the rates without node
indices, which Theorem 2 carries. -/
public theorem_wanted nash_link_weight_rule (out : Fin N → Finset (Fin N))
    (a : Fin N → Fin N → ℝ) (β δ : Fin N → ℝ) (f : Fin N → ℝ → ℝ)
    (g : Fin N → Fin N → ℝ → ℝ) (p₀ : Fin N → ℝ) (T : ℝ) (_hT : 0 < T)
    (_ha : ∀ i, ∀ j ∈ out i, 0 < a i j) (hβ : ∀ j, 0 < β j) (hδ : ∀ i, 0 < δ i)
    (hp₀ : ∀ i, p₀ i ∈ Icc 0 1)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (Icc 0 1)) (_hf_mono : ∀ i, MonotoneOn (f i) (Icc 0 1))
    (_hf_nonneg : ∀ i, ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f i y)
    (hg : ∀ i j, Differentiable ℝ (g i j)) (hg_convex : ∀ i j, StrictConvexOn ℝ univ (g i j))
    (_hg_nonneg : ∀ i j y, 0 ≤ g i j y) (_hg_min : ∀ i j y, g i j 0 ≤ g i j y)
    (wStar : Fin N → Fin N → ℝ → ℝ) (pStar : ℝ → Fin N → ℝ)
    (hNash : IsNashEquilibrium out a β δ f g p₀ T wStar pStar)
    (i : Fin N) (x : ℝ → Fin N → ℝ) (hx : IsCostate out β δ f T wStar pStar i x) :
    let φ : Fin N → ℝ → ℝ := fun j t => x t i * (1 - pStar t i) * β j * pStar t j
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ j ∈ out i,
      (-φ j t ≤ deriv (g i j) (-a i j) → wStar i j t = 0) ∧
      (deriv (g i j) (-a i j) < -φ j t → -φ j t < deriv (g i j) 0 →
        0 < wStar i j t ∧ wStar i j t < a i j ∧
          deriv (g i j) (wStar i j t - a i j) = -φ j t) ∧
      (deriv (g i j) 0 ≤ -φ j t → wStar i j t = a i j)) ∧
    ((∀ k l, g k l = fun y => y ^ 2 / 2) →
      ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ∀ j ∈ out i,
        wStar i j t = min (a i j) (max 0 (a i j - φ j t)))

end WantedExt.Biology.Epidemiology.NashLinkWeightSISWanted
