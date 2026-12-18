/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp

/-!
# A search economy with multi-worker firms

Time is continuous. Firms enter at a cost, draw a fixed productivity, post vacancies at a convex
cost and grow gradually, while a matching function brings vacancies and unemployed workers
together. Wages are bargained over the marginal surplus of each worker, and the values of firms,
of their workers and of the unemployed satisfy Hamilton–Jacobi–Bellman equations in employment
and time. A dynamic equilibrium adds optimal vacancy posting, free entry, the evolution of the
firm size density and the consistency of market tightness.

## Main definitions

* `Economy`: the primitives: the discount rate, the entry cost, the productivity distribution, the
  production function, the vacancy cost, the matching function, the destruction and separation
  rates, the unemployment income and the bargaining weight.
* `Economy.Assumptions`: the standing assumptions on the primitives.
* `Economy.q`: the rate at which a vacancy meets workers at a given market tightness.
* `Allocation`: tightness, values, vacancies, wages, the firm size density and the entry rate.
* `Economy.FirmValueEquation`, `Economy.WorkerValueEquation`, `Economy.Bargaining`,
  `Economy.IsOptimalVacancies`, `Economy.UnemployedValueEquation`: the value equations, the
  bargaining condition and optimal vacancy posting.
* `Economy.IsDynamicEquilibrium`: dynamic equilibrium.
* `Economy.Assumption1`: the condition on the production function near zero employment.

## Main results

* `Economy.q_div`: with constant returns to scale, a vacancy meets workers at rate
  $M(u, \bar v)/\bar v$ and an unemployed worker meets firms at rate $M(u, \bar v)/u$ when
  $\theta = \bar v/u$.

## Implementation notes

Employment $n$ is a nonnegative real number. An equilibrium runs from date $0$ on: its conditions
are required at every time $t \ge 0$, so that a path that starts from a given distribution of
firms at date $0$ counts. The functions of an allocation are defined at every real time and
derivatives in $t$ are two-sided; a path given on $[0, \infty)$ with right derivatives at $0$
extends linearly to $t < 0$.

The value equations, the bargaining condition and optimal vacancy posting are required at every
employment level $n > 0$ and productivity $z > 0$, and the firm's value is right-continuous at
$n = 0$, so that $J(0, t; z)$ in the free-entry condition is the value of an entrant. The
conditions on the density are required for $F$-almost every productivity, the productivities
that entrants draw. Its evolution is the balance of firms between any two sizes
$0 < n_1 \le n_2$, the integral form of (13) that its derivation in footnote 9 (p. 592) rests on:
the measure of firms with sizes in $[n_1, n_2]$ changes by the flow of firms across $n_1$, less
the flow across $n_2$, less the firms destroyed. Unlike the equation (13) at almost every size,
this lets no firms appear or vanish at interior sizes, and unlike the equation at every size, it
allows a flow that is not differentiable at some sizes.
The source writes the entry of new firms as a term $e(t) f(z) j(n)$ in (13), with $j$ the
indicator of $n = 0$; here $g$ is a density against $dn\, dF(z)$, as in (9), (14) and (15), and
entry is the limit $e(t)$ of the flow of firms across size $n$ as $n \to 0^+$.

The integrals of the equilibrium conditions are required to exist, and a dynamic equilibrium has
$u(t) > 0$ and $\bar v(t) > 0$, where $\theta(t) = \bar v(t)/u(t)$ and
$q(\theta(t)) = M(u(t), \bar v(t))/\bar v(t)$ are defined.

The value equations, the bargaining condition, optimal vacancy posting and the equilibrium
conditions take the primitives as they are; the standing assumptions are the separate predicate
`Economy.Assumptions`. There $y(\cdot; z)$ is continuous on $[0, \infty)$ and continuously
differentiable on $(0, \infty)$, which admits the Cobb–Douglas technologies $z n^\alpha$,
$\alpha \in (0, 1)$, of §3.2 (p. 593); $y$ is strictly increasing in $z$ at each $n > 0$, as
$y(0; z) = 0$ for every $z$; and the returns to scale of $M$ are required at positive arguments.
The source states the bargaining condition (2) with a weight $\varphi$ and divides by $\varphi$
and by $1 - \varphi$; `Economy.Assumptions` requires $\varphi \in (0, 1)$.

## References

* [D. Acemoglu and W. B. Hawkins, *Search with multi-worker firms* (§2, pp. 587–589, (1)–(3);
  §3.1, pp. 590–593, (4)–(15) and Definition 1; §3.2, Assumption 1,
  p. 593)][acemoglu2014multiworker].
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace Domains.Economics.Labor.MultiWorkerSearch

/-- **Search economy with multi-worker firms.** The primitives of a search economy with
multi-worker firms: a discount rate $r$, an entry cost $k$, a distribution $F$ of productivity
(a measure on $\mathbb{R}$), a production function $y(n; z)$ of employment $n$ and productivity
$z$, a vacancy-posting cost $c(v)$ of $v$ vacancies, a matching function $M(u, \bar v)$ of the
unemployed $u$ and the vacancies $\bar v$, a rate $\delta$ at which firms are destroyed, a rate
$s$ at which each employed worker separates, an income $b$ of the unemployed and a bargaining
weight $\varphi$. All of them are arbitrary.

Source: introduced here, for the model of [D. Acemoglu and W. B. Hawkins, *Search with
multi-worker firms* (§2, pp. 587–589)][acemoglu2014multiworker], in which risk-neutral workers,
of total measure one, and many risk-neutral firms discount at rate $r \ge 0$ in continuous time,
entrants draw a productivity $z > 0$ from $F$ that they keep for life, start with no workers and
meet unemployed workers through vacancies, and the primitives satisfy the conditions
`Economy.Assumptions` records, (1) and (3) among them. -/
structure Economy where
  /-- The discount rate $r$. -/
  r : ℝ
  /-- The entry cost $k$. -/
  k : ℝ
  /-- The distribution $F$ of productivity. -/
  F : Measure ℝ
  /-- The output $y(n; z)$ of a firm with productivity $z$ and $n$ workers, written `y n z`. -/
  y : ℝ → ℝ → ℝ
  /-- The cost $c(v)$ of posting $v$ vacancies. -/
  c : ℝ → ℝ
  /-- The flow $M(u, \bar v)$ of meetings between $u$ unemployed workers and $\bar v$
  vacancies. -/
  M : ℝ → ℝ → ℝ
  /-- The rate $\delta$ at which an active firm is destroyed. -/
  δ : ℝ
  /-- The rate $s$ at which each employed worker separates from the firm. -/
  s : ℝ
  /-- The income $b$ of an unemployed worker. -/
  b : ℝ
  /-- The bargaining weight $\varphi$ of the bargaining condition. -/
  φ : ℝ

/-- **Allocation of a search economy with multi-worker firms.** An allocation of a search economy
with multi-worker firms gives, at each time $t \in \mathbb{R}$, for each employment level
$n \in \mathbb{R}$ and productivity $z \in \mathbb{R}$: the market tightness $\theta(t)$, the value
$V^u(t)$ of an unemployed worker, the value $J(n, t; z)$ of a firm with productivity $z$ and $n$
workers, the value $V(n, t; z)$ of one of its workers, its vacancies $v(n, t; z)$, its wage
$w(n, t; z)$, the density $g(n, t; z)$ of firms of productivity $z$ over employment, and the entry
rate $e(t)$. All of them are arbitrary functions.

Source: introduced here, for the tuples of [D. Acemoglu and W. B. Hawkins, *Search with
multi-worker firms* (§3.1, Definition 1, p. 593)][acemoglu2014multiworker], which also record the
cumulative firm size distribution $G$ with density $g$ and the measure $x(t)$ of active firms. -/
structure Allocation where
  /-- The market tightness $\theta(t)$. -/
  θ : ℝ → ℝ
  /-- The value $V^u(t)$ of an unemployed worker. -/
  Vu : ℝ → ℝ
  /-- The value $J(n, t; z)$ of a firm, written `J n t z`. -/
  J : ℝ → ℝ → ℝ → ℝ
  /-- The value $V(n, t; z)$ of a worker of a firm, written `V n t z`. -/
  V : ℝ → ℝ → ℝ → ℝ
  /-- The vacancies $v(n, t; z)$ that a firm posts, written `v n t z`. -/
  v : ℝ → ℝ → ℝ → ℝ
  /-- The wage $w(n, t; z)$ that a firm pays, written `w n t z`. -/
  w : ℝ → ℝ → ℝ → ℝ
  /-- The density $g(n, t; z)$ of firms of productivity $z$ over employment, written
  `g n t z`. -/
  g : ℝ → ℝ → ℝ → ℝ
  /-- The entry rate $e(t)$. -/
  e : ℝ → ℝ

namespace Economy

variable (E : Economy)

/-- **Vacancy-filling rate of a search economy with multi-worker firms.** In a search economy with
multi-worker firms with matching function $M(u, \bar v)$ of the unemployed $u$ and the vacancies
$\bar v$, the rate at which a vacancy meets workers at market tightness $\theta$ is
$q(\theta) = M(1, \theta)/\theta$, with $x/0$ read as $0$.

Source: introduced here, for the rate $q(\theta) = M(u, \bar v)/\bar v$ at tightness
$\theta = \bar v/u$ of [D. Acemoglu and W. B. Hawkins, *Search with multi-worker firms* (§2,
p. 588)][acemoglu2014multiworker], which is stated there for a matching function with constant
returns to scale. -/
def q (θ : ℝ) : ℝ := E.M 1 θ / θ

/-- **Standing assumptions of a search economy with multi-worker firms.** A search economy with
multi-worker firms, with discount rate $r$, productivity distribution $F$, production function
$y(n; z)$, vacancy cost $c(v)$, matching function $M(u, \bar v)$, destruction rate $\delta$,
separation rate $s$, unemployment income $b$ and bargaining weight $\varphi$, satisfies the
standing assumptions when:

1. $r \ge 0$, and $F$ is a probability measure with $F((-\infty, 0]) = 0$;
2. for every $z > 0$, $n \mapsto y(n; z)$ is strictly increasing, strictly concave and continuous
   on $[0, \infty)$, continuously differentiable on $(0, \infty)$, with $y(0; z) = 0$, and its
   derivative $y'(n; z)$ tends to a limit smaller than $b$ as $n \to \infty$;
3. for every $n > 0$, $z \mapsto y(n; z)$ is strictly increasing on $(0, \infty)$;
4. $c$ is strictly increasing, strictly convex and continuously differentiable on $[0, \infty)$,
   and its derivative $c'(v)$ tends to $0$ as $v \to 0^+$ and to $\infty$ as $v \to \infty$;
5. for all $u, \bar v > 0$, $M(a u, a \bar v) = a M(u, \bar v)$ for every $a > 0$, and
   $M(a u, \bar v) < a M(u, \bar v)$ and $M(u, a \bar v) < a M(u, \bar v)$ for every $a > 1$;
6. $\delta > 0$, $s > 0$, $b > 0$ and $0 < \varphi < 1$.

Source: introduced here, for the assumptions of [D. Acemoglu and W. B. Hawkins, *Search with
multi-worker firms* (§2, pp. 587–589, (1) and (3))][acemoglu2014multiworker], where entrants draw
productivities $z > 0$ from $F$ and $M$ has constant returns to scale and decreasing returns to
scale in each argument; the condition $0 < \varphi < 1$ on the bargaining weight is added here,
as the source states (2) for a weight $\varphi$ without a range. -/
structure Assumptions : Prop where
  r_nonneg : 0 ≤ E.r
  isProbabilityMeasure_F : IsProbabilityMeasure E.F
  F_Iic_zero : E.F (Iic 0) = 0
  strictMonoOn_y : ∀ z, 0 < z → StrictMonoOn (fun n => E.y n z) (Ici 0)
  strictConcaveOn_y : ∀ z, 0 < z → StrictConcaveOn ℝ (Ici 0) (fun n => E.y n z)
  continuousOn_y : ∀ z, 0 < z → ContinuousOn (fun n => E.y n z) (Ici 0)
  contDiffOn_y : ∀ z, 0 < z → ContDiffOn ℝ 1 (fun n => E.y n z) (Ioi 0)
  y_zero : ∀ z, 0 < z → E.y 0 z = 0
  tendsto_deriv_y : ∀ z, 0 < z →
    ∃ L < E.b, Tendsto (fun n => deriv (fun m => E.y m z) n) atTop (𝓝 L)
  strictMonoOn_y_productivity : ∀ n, 0 < n → StrictMonoOn (E.y n) (Ioi 0)
  strictMonoOn_c : StrictMonoOn E.c (Ici 0)
  strictConvexOn_c : StrictConvexOn ℝ (Ici 0) E.c
  contDiffOn_c : ContDiffOn ℝ 1 E.c (Ici 0)
  tendsto_deriv_c_zero : Tendsto (deriv E.c) (𝓝[>] 0) (𝓝 0)
  tendsto_deriv_c_atTop : Tendsto (deriv E.c) atTop atTop
  M_smul : ∀ u v a : ℝ, 0 < u → 0 < v → 0 < a → E.M (a * u) (a * v) = a * E.M u v
  M_lt_left : ∀ u v a : ℝ, 0 < u → 0 < v → 1 < a → E.M (a * u) v < a * E.M u v
  M_lt_right : ∀ u v a : ℝ, 0 < u → 0 < v → 1 < a → E.M u (a * v) < a * E.M u v
  δ_pos : 0 < E.δ
  s_pos : 0 < E.s
  b_pos : 0 < E.b
  φ_mem : E.φ ∈ Ioo (0 : ℝ) 1

/-- **Vacancy-filling and job-finding rates of a search economy with multi-worker firms.** In a
search economy with multi-worker firms whose matching function $M$ satisfies
$M(a u, a \bar v) = a M(u, \bar v)$ for all $u, \bar v, a > 0$, let $u > 0$ unemployed workers
face $\bar v > 0$ vacancies, at tightness $\theta = \bar v/u$. Then the rate at which a vacancy
meets workers is $q(\theta) = M(1, \theta)/\theta = M(u, \bar v)/\bar v$, and the rate at which an
unemployed worker meets firms is $\theta q(\theta) = M(u, \bar v)/u$.

Source: [D. Acemoglu and W. B. Hawkins, *Search with multi-worker firms* (§2,
p. 588)][acemoglu2014multiworker]. -/
theorem q_div (hM : ∀ u v a : ℝ, 0 < u → 0 < v → 0 < a → E.M (a * u) (a * v) = a * E.M u v)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    E.q (v / u) = E.M u v / v ∧ v / u * E.q (v / u) = E.M u v / u := by
  have h := hM 1 (v / u) u one_pos (div_pos hv hu) hu
  rw [mul_one, mul_div_cancel₀ v hu.ne'] at h
  have hM1 : E.M 1 (v / u) = E.M u v / u := by
    rw [h]
    field_simp
  refine ⟨?_, ?_⟩
  · rw [q, hM1]
    field_simp
  · rw [q, hM1]
    field_simp

/-- **Firm's value equation of a search economy with multi-worker firms.** In a search economy
with multi-worker firms with discount rate $r$, destruction rate $\delta$, separation rate $s$,
production function $y(n; z)$, vacancy cost $c(v)$ and vacancy-filling rate $q(\theta)$, an
allocation with tightness $\theta(t)$, firm value $J(n, t; z)$ and wage $w(n, t; z)$ satisfies the
firm's value equation at employment $n$, time $t$ and productivity $z$ when $J$ has partial
derivatives $J_n$ in $n$ and $J_t$ in $t$ at $(n, t; z)$, the function
$v \mapsto -c(v) + q(\theta(t))\, v\, J_n(n, t; z)$ has a maximum over $v \ge 0$, and

$$(r + \delta) J - J_t = y(n; z) - n w - s n J_n
+ \max_{v \ge 0} \bigl\{-c(v) + q(\theta(t))\, v J_n\bigr\},$$

with $J$, $J_t$, $J_n$ and $w$ evaluated at $(n, t; z)$.

Source: introduced here, for the Hamilton–Jacobi–Bellman equation (4) of [D. Acemoglu and
W. B. Hawkins, *Search with multi-worker firms* (§3.1, p. 590)][acemoglu2014multiworker]. -/
def FirmValueEquation (A : Allocation) (n t z : ℝ) : Prop :=
  DifferentiableAt ℝ (fun m => A.J m t z) n ∧ DifferentiableAt ℝ (fun τ => A.J n τ z) t ∧
    ∃ x, IsGreatest ((fun v => -E.c v + E.q (A.θ t) * v * deriv (fun m => A.J m t z) n) ''
      Ici 0) x ∧
      (E.r + E.δ) * A.J n t z - deriv (fun τ => A.J n τ z) t =
        E.y n z - n * A.w n t z - E.s * n * deriv (fun m => A.J m t z) n + x

/-- **Optimal vacancy posting in a search economy with multi-worker firms.** In a search economy
with multi-worker firms with vacancy cost $c(v)$ and vacancy-filling rate $q(\theta)$, an
allocation with tightness $\theta(t)$, firm value $J(n, t; z)$ and vacancies $v(n, t; z)$ posts
vacancies optimally at employment $n$, time $t$ and productivity $z$ when $v(n, t; z) \ge 0$ and
$v(n, t; z)$ maximizes $v \mapsto -c(v) + q(\theta(t))\, v\, J_n(n, t; z)$ over $v \ge 0$, where
$J_n(n, t; z)$ is the derivative of $m \mapsto J(m, t; z)$ at $n$ (read as $0$ where it does not
exist).

Source: introduced here, for the vacancy posting (5) of [D. Acemoglu and W. B. Hawkins, *Search
with multi-worker firms* (§3.1, p. 590)][acemoglu2014multiworker]. -/
def IsOptimalVacancies (A : Allocation) (n t z : ℝ) : Prop :=
  A.v n t z ∈ Ici 0 ∧
    IsMaxOn (fun v => -E.c v + E.q (A.θ t) * v * deriv (fun m => A.J m t z) n) (Ici 0)
      (A.v n t z)

/-- **Worker's value equation of a search economy with multi-worker firms.** In a search economy
with multi-worker firms with discount rate $r$, destruction rate $\delta$, separation rate $s$ and
vacancy-filling rate $q(\theta)$, an allocation with tightness $\theta(t)$, unemployed value
$V^u(t)$, worker value $V(n, t; z)$, vacancies $v(n, t; z)$ and wage $w(n, t; z)$ satisfies the
worker's value equation at employment $n$, time $t$ and productivity $z$ when $V$ has partial
derivatives $V_n$ in $n$ and $V_t$ in $t$ at $(n, t; z)$ and

$$r V - V_t = w + (s + \delta)(V^u(t) - V) + q(\theta(t))\, v\, V_n - s n V_n,$$

with $V$, $V_t$, $V_n$, $v$ and $w$ evaluated at $(n, t; z)$.

Source: introduced here, for the Hamilton–Jacobi–Bellman equation (7) of [D. Acemoglu and
W. B. Hawkins, *Search with multi-worker firms* (§3.1, p. 591)][acemoglu2014multiworker]. -/
def WorkerValueEquation (A : Allocation) (n t z : ℝ) : Prop :=
  DifferentiableAt ℝ (fun m => A.V m t z) n ∧ DifferentiableAt ℝ (fun τ => A.V n τ z) t ∧
    E.r * A.V n t z - deriv (fun τ => A.V n τ z) t =
      A.w n t z + (E.s + E.δ) * (A.Vu t - A.V n t z) +
        E.q (A.θ t) * A.v n t z * deriv (fun m => A.V m t z) n -
          E.s * n * deriv (fun m => A.V m t z) n

/-- **Bargaining condition of a search economy with multi-worker firms.** In a search economy with
multi-worker firms with bargaining weight $\varphi$, an allocation with unemployed value $V^u(t)$,
firm value $J(n, t; z)$ and worker value $V(n, t; z)$ satisfies the bargaining condition at
employment $n$, time $t$ and productivity $z$ when $J$ has a partial derivative $J_n$ in $n$ at
$(n, t; z)$ and

$$\varphi J_n(n, t; z) = (1 - \varphi)\bigl(V(n, t; z) - V^u(t)\bigr).$$

Source: introduced here, for the bargaining equation (2) of [D. Acemoglu and W. B. Hawkins,
*Search with multi-worker firms* (§2, p. 588)][acemoglu2014multiworker]. -/
def Bargaining (A : Allocation) (n t z : ℝ) : Prop :=
  DifferentiableAt ℝ (fun m => A.J m t z) n ∧
    E.φ * deriv (fun m => A.J m t z) n = (1 - E.φ) * (A.V n t z - A.Vu t)

-- Lebesgue measure on employment `n > 0` times the productivity distribution, for the
-- aggregates `∫∫ … dn dF(z)` of the equilibrium conditions; points are pairs `(n, z)`.
@[nolint docBlame]
def firmMeasure : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod E.F

/-- **Unemployed worker's value equation of a search economy with multi-worker firms.** In a
search economy with multi-worker firms with discount rate $r$, unemployment income $b$,
productivity distribution $F$ and vacancy-filling rate $q(\theta)$, an allocation with tightness
$\theta(t)$, unemployed value $V^u(t)$, worker value $V(n, t; z)$, vacancies $v(n, t; z)$ and
density $g(n, t; z)$ satisfies the unemployed worker's value equation at time $t$ when $V^u$ is
differentiable at $t$, with derivative $V^u_t(t)$, the functions $(n, z) \mapsto v g$ and
$(n, z) \mapsto (V - V^u(t))\, v g$, evaluated at $(n, t; z)$, are integrable over $n > 0$ and $z$
against $dn\, dF(z)$, and

$$r V^u(t) - V^u_t(t) = b + \theta(t)\, q(\theta(t))\,
\frac{\int\!\!\int (V(n, t; z) - V^u(t))\, v(n, t; z)\, g(n, t; z)\, dn\, dF(z)}
{\int\!\!\int v(n, t; z)\, g(n, t; z)\, dn\, dF(z)},$$

the integrals being over $n > 0$, with $x/0$ read as $0$: the expected gain from meeting a firm,
with the firms met in proportion to their vacancies.

Source: introduced here, for the Hamilton–Jacobi–Bellman equations (8) and (10) of
[D. Acemoglu and W. B. Hawkins, *Search with multi-worker firms* (§3.1,
p. 591)][acemoglu2014multiworker]. -/
def UnemployedValueEquation (A : Allocation) (t : ℝ) : Prop :=
  DifferentiableAt ℝ A.Vu t ∧
    Integrable (fun p : ℝ × ℝ => A.v p.1 t p.2 * A.g p.1 t p.2) E.firmMeasure ∧
    Integrable (fun p : ℝ × ℝ => (A.V p.1 t p.2 - A.Vu t) * A.v p.1 t p.2 * A.g p.1 t p.2)
      E.firmMeasure ∧
    E.r * A.Vu t - deriv A.Vu t = E.b + A.θ t * E.q (A.θ t) *
      ((∫ p, (A.V p.1 t p.2 - A.Vu t) * A.v p.1 t p.2 * A.g p.1 t p.2 ∂E.firmMeasure) /
        ∫ p, A.v p.1 t p.2 * A.g p.1 t p.2 ∂E.firmMeasure)

-- The flow `(q(θ(t)) v(n, t; z) - s n) g(n, t; z)` of firms of productivity `z` across size `n`.
@[nolint docBlame]
def sizeFlow (A : Allocation) (n t z : ℝ) : ℝ :=
  (E.q (A.θ t) * A.v n t z - E.s * n) * A.g n t z

/-- **Dynamic equilibrium of a search economy with multi-worker firms.** In a search economy with
multi-worker firms with entry cost $k$, productivity distribution $F$, separation rate $s$,
destruction rate $\delta$ and vacancy-filling rate $q(\theta)$, an allocation with tightness
$\theta(t)$, values $V^u(t)$, $J(n, t; z)$ and $V(n, t; z)$, vacancies $v(n, t; z)$, wages
$w(n, t; z)$, density $g(n, t; z)$ and entry rate $e(t)$ is a dynamic equilibrium when, at every
time $t \ge 0$:

1. for every productivity $z > 0$: $J(\cdot, t; z)$ is right-continuous at $0$, and at every
   $n > 0$ the firm's value equation, the worker's value equation and the bargaining condition
   hold and vacancies are posted optimally, as `FirmValueEquation`, `WorkerValueEquation`,
   `Bargaining` and `IsOptimalVacancies` state;
2. the unemployed worker's value equation holds, as `UnemployedValueEquation` states;
3. free entry: $z \mapsto J(0, t; z)$ is $F$-integrable, $\int J(0, t; z)\, dF(z) \le k$, and
   equality holds whenever $e(t) > 0$;
4. $e(t) \ge 0$, and for $F$-almost every $z$, with
   $\Phi(n, t; z) = (q(\theta(t))\, v(n, t; z) - s n)\, g(n, t; z)$ the flow of firms across size
   $n$: $g(n, t; z) \ge 0$ for every $n > 0$; for all $0 < n_1 \le n_2$, the function
   $n \mapsto g(n, \tau; z)$ is integrable on $[n_1, n_2]$ for every $\tau$ near $t$, and
   $\tau \mapsto \int_{[n_1, n_2]} g(n, \tau; z)\, dn$ has derivative
   $\Phi(n_1, t; z) - \Phi(n_2, t; z) - \delta \int_{[n_1, n_2]} g(n, t; z)\, dn$ at $t$; and entry
   is at $n = 0$ at rate $e(t)$: $\Phi(n, t; z) \to e(t)$ as $n \to 0^+$;
5. tightness is consistent: with $u(t) = 1 - \int\!\!\int n\, g(n, t; z)\, dn\, dF(z)$ and
   $\bar v(t) = \int\!\!\int v(n, t; z)\, g(n, t; z)\, dn\, dF(z)$, the integrals over $n > 0$
   existing, $u(t) > 0$, $\bar v(t) > 0$ and $\theta(t) = \bar v(t)/u(t)$.

Source: introduced here, for the dynamic equilibrium of [D. Acemoglu and W. B. Hawkins, *Search
with multi-worker firms* (§3.1, (12)–(15), footnote 9 and Definition 1,
pp. 591–593)][acemoglu2014multiworker],
which also records the cumulative firm size distribution $G$ with density $g$ and the measure
$x(t) = \int\!\!\int g\, dn\, dF(z)$ of active firms. -/
def IsDynamicEquilibrium (A : Allocation) : Prop :=
  ∀ t, 0 ≤ t →
    (∀ z, 0 < z → ContinuousWithinAt (fun n => A.J n t z) (Ici 0) 0 ∧
      ∀ n, 0 < n → E.FirmValueEquation A n t z ∧ E.WorkerValueEquation A n t z ∧
        E.Bargaining A n t z ∧ E.IsOptimalVacancies A n t z) ∧
    E.UnemployedValueEquation A t ∧
    (Integrable (fun z => A.J 0 t z) E.F ∧ ∫ z, A.J 0 t z ∂E.F ≤ E.k ∧
      (0 < A.e t → ∫ z, A.J 0 t z ∂E.F = E.k)) ∧
    0 ≤ A.e t ∧
    (∀ᵐ z ∂E.F, (∀ n, 0 < n → 0 ≤ A.g n t z) ∧
      (∀ n₁ n₂, 0 < n₁ → n₁ ≤ n₂ →
        (∀ᶠ τ in 𝓝 t, IntegrableOn (fun n => A.g n τ z) (Icc n₁ n₂)) ∧
        HasDerivAt (fun τ => ∫ n in Icc n₁ n₂, A.g n τ z)
          (E.sizeFlow A n₁ t z - E.sizeFlow A n₂ t z - E.δ * ∫ n in Icc n₁ n₂, A.g n t z) t) ∧
      Tendsto (fun n => E.sizeFlow A n t z) (𝓝[>] 0) (𝓝 (A.e t))) ∧
    (Integrable (fun p : ℝ × ℝ => p.1 * A.g p.1 t p.2) E.firmMeasure ∧
      0 < 1 - ∫ p, p.1 * A.g p.1 t p.2 ∂E.firmMeasure ∧
      0 < ∫ p, A.v p.1 t p.2 * A.g p.1 t p.2 ∂E.firmMeasure ∧
      A.θ t = (∫ p, A.v p.1 t p.2 * A.g p.1 t p.2 ∂E.firmMeasure) /
        (1 - ∫ p, p.1 * A.g p.1 t p.2 ∂E.firmMeasure))

/-- **Assumption 1 of a search economy with multi-worker firms.** A search economy with
multi-worker firms with production function $y(n; z)$ and bargaining weight $\varphi$ satisfies
Assumption 1 when, for every productivity $z > 0$, with $y'(\nu; z)$ the derivative of
$m \mapsto y(m; z)$ at $\nu$ (read as $0$ where it does not exist), the function
$\nu \mapsto \nu^{(1 - \varphi)/\varphi}\, y'(\nu; z)$ is integrable on $[0, n]$ for every $n > 0$
and

$$n^{-(1 - \varphi)/\varphi} \int_0^n \nu^{(1 - \varphi)/\varphi}\, y'(\nu; z)\, d\nu \to 0$$

as $n \to 0^+$, the powers being the real powers of nonnegative numbers.

Source: introduced here, for Assumption 1 of [D. Acemoglu and W. B. Hawkins, *Search with
multi-worker firms* (§3.2, p. 593)][acemoglu2014multiworker]. -/
def Assumption1 : Prop :=
  ∀ z, 0 < z →
    (∀ n, 0 < n → IntervalIntegrable
      (fun ν => ν ^ ((1 - E.φ) / E.φ) * deriv (fun m => E.y m z) ν) volume 0 n) ∧
    Tendsto (fun n => n ^ (-((1 - E.φ) / E.φ)) *
      ∫ ν in (0 : ℝ)..n, ν ^ ((1 - E.φ) / E.φ) * deriv (fun m => E.y m z) ν)
      (𝓝[>] 0) (𝓝 0)

end Economy

end Domains.Economics.Labor.MultiWorkerSearch
