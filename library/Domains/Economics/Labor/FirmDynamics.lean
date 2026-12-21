/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Planning with firm dynamics and search frictions

A firm of age `a` at date `t` has two histories, of lengths `a + 1` and `t + 1`.
Ages need not be bounded by dates: incumbents can predate the planning horizon.
Firm masses are conditional on the aggregate history. Only the welfare calculation
weights that history by its probability.

`Feasible` imposes the initial conditions, choices, dynamics and labor constraint.
`IsPlanningSolution` compares allocations by discounted expected net output. The
objective is a relation so a divergent series does not acquire a default value of zero.

## References

* [L. Kaas and P. Kircher, *Efficient firm dynamics in a frictional labor market*
  (accepted manuscript, §2.1, footnote 10 and §2.3.1,
  (9)–(13))][kaas2015efficient] (not read; unverified).
-/

@[expose] public section

noncomputable section

namespace Domains.Economics.Labor.FirmDynamics

open Convexity Filter Set
open scoped NNReal Topology

/-- Productivity observations from the initial draw through index `n`, inclusive. -/
abbrev History (S : Finset ℝ) (n : ℕ) := Fin (n + 1) → ↥S

/-- Primitives of the labor market on finite idiosyncratic and aggregate productivity sets
`X` and `Z`. The discount factor is in `(0, 1)`, unemployment income and operating cost are
nonnegative, and the lower bounds on exit and separation lie in `(0, 1]` and `[0, 1]`.
The initial draws and each transition row are probability vectors. Production is continuous,
strictly increasing and strictly concave on nonnegative employment, twice differentiable on
positive employment, with marginal product tending to infinity at zero and to zero at infinity.
Recruitment cost is twice differentiable at admissible inputs. Net production increases strictly
in employment and effective productivity and is strictly concave in vacancies and employment.
The inverse matching function is an increasing, strictly convex, twice differentiable bijection
from `[0, 1)` onto `[0, ∞)`, starting at zero with slope at least one and slope tending to
infinity at one. Derivatives at included endpoints are taken within the domain.

Source: [L. Kaas and P. Kircher, *Efficient firm dynamics in a frictional labor market*
(accepted manuscript, §2.1, including footnote 10)][kaas2015efficient] (not read; unverified). -/
structure Economy (X Z : Finset ℝ) where
  /-- Workers' discount factor. -/
  β : ℝ
  discount : β ∈ Ioo 0 1
  /-- Income in unemployment. -/
  b : ℝ
  income_nonneg : 0 ≤ b
  /-- Operating cost per firm and period. -/
  f : ℝ
  operating_nonneg : 0 ≤ f
  /-- Setup cost in the current aggregate state. -/
  K : Z → ℝ
  /-- Minimum exit probability. -/
  δ₀ : ℝ
  exit_floor : δ₀ ∈ Ioc 0 1
  /-- Minimum separation rate. -/
  s₀ : ℝ
  separation_floor : s₀ ∈ Icc 0 1
  /-- Entrants' productivity distribution. -/
  π₀ : StdSimplex ℝ X
  /-- Idiosyncratic transition law given current productivity. -/
  π : X → StdSimplex ℝ X
  /-- Distribution of the initial aggregate shock. -/
  ψ₀ : StdSimplex ℝ Z
  /-- Aggregate transition law given the current shock. -/
  ψ : Z → StdSimplex ℝ Z
  /-- Mass and employment per firm of each positive-age cohort at date zero. -/
  initial : ∀ {a : ℕ}, History X (a + 1) → History Z 0 → ℝ≥0 × ℝ≥0
  /-- Output per unit of effective productivity. -/
  F : ℝ → ℝ
  continuous : ContinuousOn F (Ici 0)
  increasing : StrictMonoOn F (Ici 0)
  concave : StrictConcaveOn ℝ (Ici 0) F
  differentiable : DifferentiableOn ℝ F (Ioi 0)
  twice_differentiable : DifferentiableOn ℝ (deriv F) (Ioi 0)
  marginal_zero : Tendsto (deriv F) (𝓝[>] 0) atTop
  marginal_infty : Tendsto (deriv F) atTop (𝓝 0)
  /-- Cost at `(vacancies, employment, effective productivity)`. -/
  C : ℝ × ℝ × ℝ → ℝ
  cost_smooth : ∀ p ∈ image2 (· * ·) (X : Set ℝ) (Z : Set ℝ), ∀ V ≥ 0, ∀ L ≥ 0,
    let D : Set (ℝ × ℝ × ℝ) := Ici 0 ×ˢ Ici 0 ×ˢ univ
    DifferentiableWithinAt ℝ C D (V, L, p) ∧
      DifferentiableWithinAt ℝ (fderivWithin ℝ C D) D (V, L, p)
  net_increasing : ∀ V ≥ 0, StrictMonoOn (fun q : ℝ × ℝ ↦ q.2 * F q.1 - C (V, q.1, q.2))
    (Ici 0 ×ˢ image2 (· * ·) (X : Set ℝ) (Z : Set ℝ))
  net_concave : ∀ p ∈ image2 (· * ·) (X : Set ℝ) (Z : Set ℝ),
    StrictConcaveOn ℝ (Ici 0 ×ˢ Ici 0) (fun q : ℝ × ℝ ↦ p * F q.2 - C (q.1, q.2, p))
  /-- Searchers per vacancy needed for a given fill probability. -/
  queue : ℝ → ℝ
  inverse_matching : BijOn queue (Ico 0 1) (Ici 0)
  queue_increasing : StrictMonoOn queue (Ico 0 1)
  queue_convex : StrictConvexOn ℝ (Ico 0 1) queue
  queue_differentiable : DifferentiableOn ℝ queue (Ico 0 1)
  queue_twice_differentiable : DifferentiableOn ℝ (derivWithin queue (Ico 0 1)) (Ico 0 1)
  queue_zero : queue 0 = 0
  slope_zero : 1 ≤ derivWithin queue (Ico 0 1) 0
  slope_one : Tendsto (derivWithin queue (Ico 0 1)) (𝓝[<] 1) atTop

/-- The mass of a cohort, employment per firm, and the four decisions for firms in it.
Bounds and the laws relating successive cohorts are imposed by `Feasible`. -/
structure Cohort where
  /-- Firm mass conditional on aggregate history. -/
  mass : ℝ
  /-- Workers per firm. -/
  labor : ℝ
  /-- Probability of firm exit. -/
  exit : ℝ
  /-- Share of workers separating. -/
  separation : ℝ
  /-- Vacancies posted per firm. -/
  vacancies : ℝ
  /-- Probability that a vacancy is filled. -/
  fill : ℝ

/-- An entry mass at each aggregate history and a cohort at each pair of histories. -/
structure Allocation (X Z : Finset ℝ) where
  /-- Mass entering before the idiosyncratic draw. -/
  entry : ∀ {t : ℕ}, History Z t → ℝ
  /-- Cohort indexed by idiosyncratic and aggregate history, respectively. -/
  cohort : ∀ {a t : ℕ}, History X a → History Z t → Cohort

variable {X Z : Finset ℝ} (E : Economy X Z) (A : Allocation X Z)

/-- Probability of the aggregate history: initial probability times the successive
one-step transition probabilities. -/
def Economy.historyProbability {t : ℕ} (z : History Z t) : ℝ :=
  E.ψ₀.weights (z 0) * ∏ i : Fin t, (E.ψ (z i.castSucc)).weights (z i.succ)

/-- A feasible plan has nonnegative entry, firm mass, employment and vacancies. Exit and
separation range from their respective floors to one; the fill probability lies in `[0, 1)`.
Incumbents start at the given mass and employment. Entrants have no workers and split according
to `π₀`. At every history, even one of probability zero, the next mass is the surviving mass
times the idiosyncratic transition probability. Next employment per firm is retained labor plus
filled vacancies. Employment plus workers searching for vacancies, summed across all ages and
idiosyncratic histories at each aggregate history, uses at most the unit mass of workers.

Source: [L. Kaas and P. Kircher, *Efficient firm dynamics in a frictional labor market*
(accepted manuscript, §2.3.1, (9)–(13))][kaas2015efficient] (not read; unverified).
Here mass is conditional on the aggregate history, so only idiosyncratic transitions enter
its recursion. -/
structure Feasible : Prop where
  entry_nonneg : ∀ {t} (z : History Z t), 0 ≤ A.entry z
  bounds : ∀ {a t} (x : History X a) (z : History Z t),
    let c := A.cohort x z
    0 ≤ c.mass ∧ 0 ≤ c.labor ∧ c.exit ∈ Icc E.δ₀ 1 ∧ c.separation ∈ Icc E.s₀ 1 ∧
      0 ≤ c.vacancies ∧ c.fill ∈ Ico 0 1
  initial : ∀ {a} (x : History X (a + 1)) (z : History Z 0),
    (A.cohort x z).mass = (E.initial x z).1 ∧ (A.cohort x z).labor = (E.initial x z).2
  entrants : ∀ {t} (x : History X 0) (z : History Z t),
    (A.cohort x z).mass = E.π₀.weights (x 0) * A.entry z ∧ (A.cohort x z).labor = 0
  transition : ∀ {a t} (x : History X a) (z : History Z t) (x' : X) (z' : Z),
    let c := A.cohort x z
    let d := A.cohort (Fin.snoc x x') (Fin.snoc z z')
    d.mass = (1 - c.exit) * (E.π (x (Fin.last a))).weights x' * c.mass ∧
      d.labor = (1 - c.separation) * c.labor + c.fill * c.vacancies
  resource : ∀ {t} (z : History Z t), ∃ u : ℝ, u ≤ 1 ∧
    HasSum (fun a ↦ ∑ x : History X a,
      let c := A.cohort x z
      c.mass * (c.labor + E.queue c.fill * c.vacancies)) u

/-- Real discounted expected surplus. At each positive-probability history the contribution
of a cohort is its mass times `xz F(L) - b L - f - C(V,L,xz)`. Sum over productivity histories
and ages, subtract setup costs for all entrants, then take expectations and discount by date.
Both series use ordinary partial sums in increasing index order.

Source: [L. Kaas and P. Kircher, *Efficient firm dynamics in a frictional labor market*
(accepted manuscript, §2.3.1, (12))][kaas2015efficient] (not read; unverified). -/
def HasWelfare (w : ℝ) : Prop :=
  ∃ flow : ∀ t, History Z t → ℝ,
    (∀ t (z : History Z t), E.historyProbability z ≠ 0 →
      HasSum (fun a ↦ ∑ x : History X a,
        let c := A.cohort x z
        let p := (x (Fin.last a) : ℝ) * (z (Fin.last t) : ℝ)
        c.mass * (p * E.F c.labor - E.b * c.labor - E.f - E.C (c.vacancies, c.labor, p)))
        (flow t z) (SummationFilter.conditional ℕ)) ∧
    HasSum (fun t ↦ ∑ z : History Z t, E.β ^ t * E.historyProbability z *
      (-E.K (z (Fin.last t)) * A.entry z + flow t z)) w (SummationFilter.conditional ℕ)

/-- **Planning problem for a frictional labor market with firm dynamics.** For a unit mass
of infinitely lived risk-neutral workers in economy `E`, a solution is a feasible allocation
`A` attaining the greatest real discounted expected surplus. The planner chooses entry by
aggregate history and exit, separation, vacancies and fill probability by both histories.
`Feasible` includes the initial and entrant conditions, conditional firm masses, employment
dynamics and the unit labor constraint. `HasWelfare` counts output less foregone unemployment
income, operating costs, recruiting costs and entry costs. No existence assertion is made.

Source: [L. Kaas and P. Kircher, *Efficient firm dynamics in a frictional labor market*
(accepted manuscript, §2.1, footnote 10 and §2.3.1,
(9)–(13))][kaas2015efficient] (not read; unverified). -/
def IsPlanningSolution : Prop :=
  Feasible E A ∧ ∃ w, HasWelfare E A w ∧
    ∀ B : Allocation X Z, Feasible E B → ∀ v, HasWelfare E B v → v ≤ w

end Domains.Economics.Labor.FirmDynamics
