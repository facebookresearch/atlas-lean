/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Basic

@[expose] public noncomputable section

namespace WantedExt.Economics.OhnsorgeTrefler

open MeasureTheory
open scoped BigOperators

def industries : Set ℝ := Set.Icc 0 1

def positiveAttributes : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.Ioi 0

def logPrice (P : ℝ → ℝ) (i : ℝ) : ℝ := Real.log (P i)

def logTask (T : ℝ → ℝ → ℝ → ℝ) (s i : ℝ) : ℝ :=
  Real.log (T (Real.exp s) 1 i)

def earnings (T : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (H L i : ℝ) : ℝ :=
  P i * T (H / L) 1 i * L

def logEarnings (T : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (s l i : ℝ) : ℝ :=
  logPrice P i + logTask T s i + l

def intensity (T : ℝ → ℝ → ℝ → ℝ) (H L i : ℝ) : ℝ :=
  deriv (fun h => T h L i) H / deriv (fun l => T H l i) L

structure ValidTechnology (T : ℝ → ℝ → ℝ → ℝ) : Prop where
  positive : ∀ H L i, 0 < H → 0 < L → i ∈ industries → 0 < T H L i
  smooth :
    DifferentiableOn ℝ (fun x : (ℝ × ℝ) × ℝ => T x.1.1 x.1.2 x.2)
        (positiveAttributes ×ˢ industries) ∧
      DifferentiableOn ℝ
        (fderivWithin ℝ (fun x : (ℝ × ℝ) × ℝ => T x.1.1 x.1.2 x.2)
          (positiveAttributes ×ˢ industries))
        (positiveAttributes ×ˢ industries)
  marginalH : ∀ H L i, 0 < H → 0 < L → i ∈ industries →
    0 < deriv (fun h => T h L i) H
  marginalL : ∀ H L i, 0 < H → 0 < L → i ∈ industries →
    0 < deriv (fun l => T H l i) L
  constantReturns : ∀ H L i k, 0 < H → 0 < L → i ∈ industries → 0 < k →
    T (k * H) (k * L) i = k * T H L i
  noReversals : ∀ H L, 0 < H → 0 < L →
    StrictMonoOn (intensity T H L) industries

theorem logEarnings_eq_log (T : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ)
    (H L i : ℝ) (hH : 0 < H) (hL : 0 < L) (hP : 0 < P i)
    (hT : 0 < T (H / L) 1 i) :
    logEarnings T P (Real.log (H / L)) (Real.log L) i =
      Real.log (earnings T P H L i) := by
  simp only [logEarnings, logPrice, logTask, earnings, Real.exp_log (div_pos hH hL)]
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hP) (ne_of_gt hT)) (ne_of_gt hL),
    Real.log_mul (ne_of_gt hP) (ne_of_gt hT)]

theorem logTask_deriv_pos (T : ℝ → ℝ → ℝ → ℝ) (s i : ℝ)
    (hT : 0 < T (Real.exp s) 1 i)
    (hH : 0 < deriv (fun h => T h 1 i) (Real.exp s)) :
    0 < deriv (fun r => logTask T r i) s := by
  have hd := (differentiableAt_of_deriv_ne_zero (ne_of_gt hH)).hasDerivAt
  have hc := hd.comp s (Real.hasDerivAt_exp s)
  have hl : HasDerivAt (fun r => Real.log (T (Real.exp r) 1 i))
      (deriv (fun h => T h 1 i) (Real.exp s) * Real.exp s / T (Real.exp s) 1 i) s :=
    hc.log (ne_of_gt hT)
  change 0 < deriv (fun r => Real.log (T (Real.exp r) 1 i)) s
  rw [hl.deriv]
  exact div_pos (mul_pos hH (Real.exp_pos s)) hT

theorem optimalIndustry_iff (T : ℝ → ℝ → ℝ → ℝ) (P : ℝ → ℝ) (s l i : ℝ) :
    IsMaxOn (fun j => logEarnings T P s l j) industries i ↔
      IsMaxOn (fun j => logPrice P j + logTask T s j) industries i := by
  simp only [isMaxOn_iff, logEarnings, add_le_add_iff_right]

structure NormalParameters where
  meanS : ℝ
  sdS : ℝ
  sdL : ℝ
  correlation : ℝ

structure Data (n : ℕ) where
  task : ℝ → ℝ → ℝ → ℝ
  density : Fin (n + 1) → ℝ × ℝ → ℝ
  demand : (ℝ → ℝ) → Fin (n + 1) → ℝ → ℝ
  normalParameters : Option (Fin (n + 1) → NormalParameters)

def workerLaw (n : ℕ) (D : Data n) (c : Fin (n + 1)) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (D.density c x))

def workerCDF (n : ℕ) (D : Data n) (c : Fin (n + 1)) (s l : ℝ) : ℝ :=
  (workerLaw n D c (Set.Iic s ×ˢ Set.Iic l)).toReal

structure ValidEndowments (n : ℕ) (D : Data n) : Prop where
  nonnegative : ∀ c x, 0 ≤ D.density c x
  measurable : ∀ c, Measurable (D.density c)
  integrable : ∀ c, Integrable (D.density c) volume
  unitMass : ∀ c, ∫ x, D.density c x = 1
  normal : ∀ params, D.normalParameters = some params → ∀ c,
    0 < (params c).sdS ∧ 0 < (params c).sdL ∧ |(params c).correlation| < 1 ∧
    ProbabilityTheory.IsGaussian (workerLaw n D c) ∧
    (∫ x, x.1 ∂workerLaw n D c) = (params c).meanS ∧
    (∫ x, x.2 ∂workerLaw n D c) = 0 ∧
    (∫ x, (x.1 - (params c).meanS) ^ 2 ∂workerLaw n D c) = (params c).sdS ^ 2 ∧
    (∫ x, x.2 ^ 2 ∂workerLaw n D c) = (params c).sdL ^ 2 ∧
    (∫ x, (x.1 - (params c).meanS) * x.2 ∂workerLaw n D c) =
      (params c).correlation * (params c).sdS * (params c).sdL

structure State where
  price : ℝ → ℝ
  assignment : ℝ → ℝ

def outputIntegrand (n : ℕ) (D : Data n) (E : State) (c : Fin (n + 1))
    (s l : ℝ) : ℝ :=
  Real.exp (logTask D.task s (E.assignment s) + l) * D.density c (s, l)

def outputPerS (n : ℕ) (D : Data n) (E : State) (c : Fin (n + 1)) (s : ℝ) : ℝ :=
  ∫ l, outputIntegrand n D E c s l

def industrySupply (n : ℕ) (D : Data n) (E : State) (c : Fin (n + 1)) : Measure ℝ :=
  (volume.withDensity (fun s => ENNReal.ofReal (outputPerS n D E c s))).map E.assignment

def industryDemand (n : ℕ) (D : Data n) (E : State) (c : Fin (n + 1)) : Measure ℝ :=
  (volume.restrict industries).withDensity (fun i => ENNReal.ofReal (D.demand E.price c i))

structure IsEquilibrium (n : ℕ) (D : Data n) (E : State) : Prop where
  positivePrices : ∀ i ∈ industries, 0 < E.price i
  measurablePrices : Measurable E.price
  assignmentRange : ∀ s, E.assignment s ∈ industries
  measurableAssignment : Measurable E.assignment
  workerOptimality : ∀ s,
    IsMaxOn (fun i => logPrice E.price i + logTask D.task s i) industries (E.assignment s)
  outputSections : ∀ c s, Integrable (outputIntegrand n D E c s) volume
  measurableOutput : ∀ c, Measurable (outputPerS n D E c)
  finiteOutput : ∀ c, Integrable (outputPerS n D E c) volume
  nonnegativeDemand : ∀ c i, i ∈ industries → 0 ≤ D.demand E.price c i
  measurableDemand : ∀ c, Measurable (D.demand E.price c)
  finiteDemand : ∀ c, IntegrableOn (D.demand E.price c) industries
  finiteSupplyValue : ∀ c,
    Integrable (fun s => E.price (E.assignment s) * outputPerS n D E c s) volume
  finiteDemandValue : ∀ c,
    IntegrableOn (fun i => E.price i * D.demand E.price c i) industries
  marketClearing : (∑ c, industrySupply n D E c) = ∑ c, industryDemand n D E c
  balancedTrade : ∀ c,
    (∫ s, E.price (E.assignment s) * outputPerS n D E c s) =
      ∫ i in industries, E.price i * D.demand E.price c i

/-- **Ohnsorge–Trefler model of trade with two-attribute heterogeneous workers.**
For a natural number $n$, the model is the correspondence $M$ that sends model data $D$
(technology, worker endowments, demands and optional normal parameters, described below)
to the set $M(D)$ of states $E$ (prices and a selection of industries, described below):
$E \in M(D)$ if and only if $D$ satisfies the technology and endowment conditions below
and $E$ is an equilibrium for $D$ in the sense below (in Lean, the structures
`ValidTechnology`, `ValidEndowments` and `IsEquilibrium`).
There are $n + 1$ countries, industries are indexed by $i \in [0, 1]$, and workers supply
inseparable positive attributes $(H, L)$. Tasks $T(H, L, i)$ are positive on
$(0, \infty)^2 \times [0, 1]$ and twice differentiable there as a function of $(H, L, i)$
jointly, with derivatives taken within this set (one-sided in $i$ at $i = 0$ and $i = 1$);
they have strictly positive marginal products $\partial T/\partial H$ and
$\partial T/\partial L$ and constant returns, $T(kH, kL, i) = k\,T(H, L, i)$ for $k > 0$.
Industry intensity is $(\partial T/\partial H)/(\partial T/\partial L)$; at every positive
bundle $(H, L)$ it increases strictly with $i$, fixing the ordering without factor intensity
reversals.

With $P(i) > 0$ the common price of industry $i$'s good for $i \in [0, 1]$, earnings are
$W(H, L, i) = P(i)\,T(H/L, 1, i)\,L$. The coordinates are $s = \log(H/L)$ and
$l = \log L$; $p(i) = \log P(i)$, $t(s, i) = \log T(e^{s}, 1, i)$, and
$w(s, l, i) = p(i) + t(s, i) + l$.
Worker optimality: a common measurable selection $i(s)$, depending only on $s$,
maximizes $p(i) + t(s, i)$ over $i \in [0, 1]$.
No uniqueness or existence of this selection or of equilibrium is asserted.

Each country $c$ has a nonnegative measurable integrable density $f_{sl,c}$ of worker
types $(s, l)$, with mass one; $F_{sl,c}(s, l)$ is its induced measure of
$(-\infty, s] \times (-\infty, l]$.
Optional normal parameters, one set per country $c$, require country $c$'s joint law of
$(s, l)$ to be Gaussian with means $(\mu_c, 0)$, positive standard deviations
$\sigma_{s,c}, \sigma_{l,c}$, and correlation $\rho_c$ with $|\rho_c| < 1$, specified by the
first and centered second moments.
Normality is not required otherwise.

Output is per unit of $s$:
$Y_c(i(s)) = \int_{-\infty}^{\infty} e^{t(s, i(s)) + l} f_{sl,c}(s, l)\,dl$.
Here $Y_c(i(s))$ denotes an $s$-indexed quantity, not a density per unit of industry.
Country supply is the pushforward of $Y_c(i(s))\,ds$ by $s \mapsto i(s)$.
Demand is a nonnegative density on $[0, 1]$, allowed to depend on the common price.
Competitive earnings use that same producer price without trade wedges.
International clearing equates the sums of country supply and demand measures;
balanced trade equates each country's supply revenue and demand expenditure.
The density, selection, prices, output and demands have the measurability and
finite-integral conditions stated in `ValidEndowments` and `IsEquilibrium`.

Source: F. Ohnsorge and D. Trefler, "Sorting it out: international trade with
heterogeneous workers", Journal of Political Economy 115(5):868–892 (2007),
Sections II, III and V, equations (1)–(3) and (6), and footnote 3.
https://doi.org/10.1086/523657 -/
def_wanted ohnsorgeTreflerModel (n : ℕ) :
    {M : Data n → Set State // ∀ (D : Data n) (E : State),
      E ∈ M D ↔ ValidTechnology D.task ∧ ValidEndowments n D ∧ IsEquilibrium n D E}

end WantedExt.Economics.OhnsorgeTrefler
