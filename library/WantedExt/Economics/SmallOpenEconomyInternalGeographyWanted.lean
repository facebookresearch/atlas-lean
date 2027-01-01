/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic

/-! # Small open economy with internal geography -/

@[expose] public section

open MeasureTheory
open scoped Interval

namespace WantedExt.Economics.SmallOpenEconomyInternalGeographyWanted

structure LocalOutcome where
  population : ℝ
  laborX : ℝ
  laborM : ℝ
  landX : ℝ
  landM : ℝ
  wage : ℝ
  rent : ℝ
  priceX : ℝ
  priceM : ℝ
  consX : ℝ
  consM : ℝ

structure ModelData where
  relPrice : LocalOutcome → ℝ
  costOfLiving : LocalOutcome → ℝ
  utility : LocalOutcome → ℝ
  outputX : ℝ → ℝ → ℝ
  outputM : ℝ → ℝ → ℝ
  profitX : ℝ → LocalOutcome → ℝ
  profitM : ℝ → LocalOutcome → ℝ
  tradeCostAvg0 : ℝ
  tradeCostAvg1 : ℝ
  normConst : ℝ
  autarkyPrice : ℝ
  IsLocalEquilibrium : ℝ → ℝ → LocalOutcome → Prop
  IsGeneralEquilibrium : ℝ → (ℝ → LocalOutcome) → Prop

/-- **Small open economy with internal geography.** Locations are indexed by distance
`l ∈ [0, maxDist]` to the nearest international gate, with ports at `l = 0`. Fix
`maxDist > 0`, a national labor endowment `N > 0`, a land intensity `α ∈ (0, 1)`, a
relative unit cost `a > 0`, iceberg rates `tau0X, tau0M, tau1X, tau1M ≥ 0` (of each unit
of the good shipped from a port to the rest of the world, `exp (-tau0X)` respectively
`exp (-tau0M)` arrives; within-country rates per unit of distance), a world relative
price `pStar > 0`, a nonnegative land density `landDensity` on `[0, maxDist]` with
`∫ l in 0..maxDist, landDensity l = 1` (national land normalized to `1`), a unit
expenditure function `unitExpend`, positive, increasing and concave on `(0, ∞)`
(homothetic preferences), and unit costs `unitCostX, unitCostM > 0` on `[0, maxDist]`
with `unitCostX l / unitCostM l = a` at every location.

A local outcome collects population density `population`, labor demands `laborX, laborM`
per unit of land, land uses `landX, landM`, factor prices `wage, rent`, goods prices
`priceX, priceM`, and goods consumption `consX, consM`. The relative price is
`relPrice o = priceX / priceM`, the cost-of-living index is
`costOfLiving o = priceM * unitExpend (relPrice o)`, and indirect utility is
`utility o = wage / costOfLiving o`. Output per unit of land is
`outputX n l = normConst * n ^ (1 - α) / unitCostX l` (and symmetrically for `M`) for
`n ≥ 0` and `l ∈ [0, maxDist]`, where
`normConst = α ^ (-α) * (1 - α) ^ (-(1 - α))`. Profits per unit of land are the maxima
`profitX l o = max_{n ≥ 0} (priceX * outputX n l - wage * n - rent)` (and symmetrically
for `M`), specified where wages and goods prices are positive. Average iceberg rates are
`tradeCostAvg0 = (tau0X + tau0M) / 2` and `tradeCostAvg1 = (tau1X + tau1M) / 2`. The
autarky price is `autarkyPrice = a`.

A local equilibrium at `l`, given goods prices and the national real wage `uStar`, is a
local outcome at `l ∈ [0, maxDist]` with nonnegative population, labor, land and
consumption, positive wages and goods prices and nonnegative rents, satisfying
`utility o ≤ uStar` with equality if `population > 0`; `profitX l o ≤ 0` with equality
if `landX > 0` (and symmetrically for `M`); land clearing
`landX + landM = landDensity l`; labor clearing
`laborX * landX + laborM * landM = population * landDensity l`; the budget
`priceX * consX + priceM * consM = (wage * population + rent) * landDensity l`; and
balanced trade
`priceX * (outputX laborX l * landX - consX) +
priceM * (outputM laborM l * landM - consM) = 0` at `l`.

A general equilibrium given world prices with relative price `pStar` is a real wage
`uStar` and a family of local outcomes forming local equilibria at every
`l ∈ [0, maxDist]`, with relative prices satisfying the no-arbitrage conditions
`exp (-2 * tradeCostAvg0) ≤ relPrice (o 0) / pStar ≤ exp (2 * tradeCostAvg0)` and
`exp (-2 * tradeCostAvg1 * l) ≤ relPrice (o l) / relPrice (o 0) ≤
exp (2 * tradeCostAvg1 * l)` at every location, and national labor-market clearing
`∫ l in 0..maxDist, (o l).population * landDensity l = N`.

Integrability of the land density and of the land-weighted population profile are formal domain
conventions; all powers are real powers. Nonnegativity of population, labor, land and
consumption, positivity of wages, goods prices and the expenditure function, and the
expenditure budget closing balanced trade are standard regularity conditions.

Intended source: A. K. Coşar and P. D. Fajgelbaum, "Internal geography, international
trade, and regional specialization", American Economic Journal: Microeconomics
8(1):24–56, 2016, https://doi.org/10.1257/mic.20140145, published version, Section I
(geography and trade costs, endowments, preferences (1), technology (2)–(4),
Definition 1 of a local equilibrium with (6)–(9)) and Section I.B (no-arbitrage
conditions (11)–(13), Definition 2 with (14), the autarky price). -/
def_wanted smallOpenEconomyInternalGeography
    (maxDist N α a tau0X tau0M tau1X tau1M pStar : ℝ)
    (landDensity unitExpend unitCostX unitCostM : ℝ → ℝ)
    (hDist : 0 < maxDist)
    (hN : 0 < N)
    (hα : α ∈ Set.Ioo 0 1)
    (ha : 0 < a)
    (ht0X : 0 ≤ tau0X)
    (ht0M : 0 ≤ tau0M)
    (ht1X : 0 ≤ tau1X)
    (ht1M : 0 ≤ tau1M)
    (hpStar : 0 < pStar)
    (hLandNonneg : ∀ l ∈ Set.Icc 0 maxDist, 0 ≤ landDensity l)
    (hLand : IntervalIntegrable landDensity volume 0 maxDist ∧
      (∫ l in (0 : ℝ)..maxDist, landDensity l) = 1)
    (hExpMono : MonotoneOn unitExpend (Set.Ioi 0))
    (hExpConc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) unitExpend)
    (hExpPos : ∀ p ∈ Set.Ioi 0, 0 < unitExpend p)
    (hCostPos : ∀ l ∈ Set.Icc 0 maxDist, 0 < unitCostX l ∧ 0 < unitCostM l)
    (hCostRatio : ∀ l ∈ Set.Icc 0 maxDist, unitCostX l / unitCostM l = a) :
    { data : ModelData //
      (∀ o : LocalOutcome, data.relPrice o = o.priceX / o.priceM) ∧
      (∀ o : LocalOutcome,
        data.costOfLiving o = o.priceM * unitExpend (data.relPrice o)) ∧
      (∀ o : LocalOutcome, data.utility o = o.wage / data.costOfLiving o) ∧
      (∀ (n l : ℝ), 0 ≤ n → l ∈ Set.Icc 0 maxDist →
        data.outputX n l = data.normConst * n ^ (1 - α) / unitCostX l) ∧
      (∀ (n l : ℝ), 0 ≤ n → l ∈ Set.Icc 0 maxDist →
        data.outputM n l = data.normConst * n ^ (1 - α) / unitCostM l) ∧
      (∀ (l : ℝ) (o : LocalOutcome), l ∈ Set.Icc 0 maxDist →
        0 < o.wage → 0 < o.priceX → 0 < o.priceM →
        IsGreatest {v : ℝ | ∃ n : ℝ, 0 ≤ n ∧
          v = o.priceX * data.outputX n l - o.wage * n - o.rent}
          (data.profitX l o)) ∧
      (∀ (l : ℝ) (o : LocalOutcome), l ∈ Set.Icc 0 maxDist →
        0 < o.wage → 0 < o.priceX → 0 < o.priceM →
        IsGreatest {v : ℝ | ∃ n : ℝ, 0 ≤ n ∧
          v = o.priceM * data.outputM n l - o.wage * n - o.rent}
          (data.profitM l o)) ∧
      (data.tradeCostAvg0 = (tau0X + tau0M) / 2 ∧
        data.tradeCostAvg1 = (tau1X + tau1M) / 2) ∧
      (data.normConst = α ^ (-α) * (1 - α) ^ (-(1 - α))) ∧
      (data.autarkyPrice = a) ∧
      (∀ (l : ℝ) (uStar : ℝ) (o : LocalOutcome),
        data.IsLocalEquilibrium l uStar o ↔
        l ∈ Set.Icc 0 maxDist ∧
        0 ≤ o.population ∧ 0 ≤ o.laborX ∧ 0 ≤ o.laborM ∧
        0 ≤ o.landX ∧ 0 ≤ o.landM ∧
        0 < o.wage ∧ 0 ≤ o.rent ∧ 0 < o.priceX ∧ 0 < o.priceM ∧
        0 ≤ o.consX ∧ 0 ≤ o.consM ∧
        (data.utility o ≤ uStar ∧ (0 < o.population → data.utility o = uStar)) ∧
        (data.profitX l o ≤ 0 ∧ (0 < o.landX → data.profitX l o = 0)) ∧
        (data.profitM l o ≤ 0 ∧ (0 < o.landM → data.profitM l o = 0)) ∧
        o.landX + o.landM = landDensity l ∧
        o.laborX * o.landX + o.laborM * o.landM = o.population * landDensity l ∧
        o.priceX * o.consX + o.priceM * o.consM =
          (o.wage * o.population + o.rent) * landDensity l ∧
        o.priceX * (data.outputX o.laborX l * o.landX - o.consX) +
          o.priceM * (data.outputM o.laborM l * o.landM - o.consM) = 0) ∧
      (∀ (uStar : ℝ) (o : ℝ → LocalOutcome),
        data.IsGeneralEquilibrium uStar o ↔
        (∀ l ∈ Set.Icc 0 maxDist, data.IsLocalEquilibrium l uStar (o l)) ∧
        (Real.exp (-2 * data.tradeCostAvg0) ≤ data.relPrice (o 0) / pStar ∧
          data.relPrice (o 0) / pStar ≤ Real.exp (2 * data.tradeCostAvg0)) ∧
        (∀ l ∈ Set.Icc 0 maxDist,
          Real.exp (-2 * data.tradeCostAvg1 * l) ≤
            data.relPrice (o l) / data.relPrice (o 0) ∧
          data.relPrice (o l) / data.relPrice (o 0) ≤
            Real.exp (2 * data.tradeCostAvg1 * l)) ∧
        IntervalIntegrable (fun l => (o l).population * landDensity l)
          volume 0 maxDist ∧
        (∫ l in (0 : ℝ)..maxDist, (o l).population * landDensity l) = N) }

end WantedExt.Economics.SmallOpenEconomyInternalGeographyWanted
