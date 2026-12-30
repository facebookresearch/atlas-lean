/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Adsorption.ReducedSpreadingPressure
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition

/-! # Ideal adsorbed solution theory -/

@[expose] public section

namespace Domains.Chemistry.Adsorption.IdealAdsorbedSolutionTheory

open Chemistry.Amounts (moleFraction)
open Domains.Chemistry.Adsorption.ReducedSpreadingPressure (reducedSpreadingPressure)
open MeasureTheory
open scoped BigOperators

/-- At fixed temperature and for one adsorbent, let `q₀ i` be the pure-component isotherms, all on
one loading basis, and `f i` the bulk partial fugacities. For at least two components, an ideal
adsorbed solution consists of mole fractions `x i ∈ (0, 1]` and positive reference fugacities `p i`
with `f i = p i * x i` (so `f i > 0`). Each pure loading is nonnegative on `(0, p i]` and positive
at `p i`, and its ratio to fugacity is integrable on `(0, p i]`. The reduced spreading pressures
at the reference fugacities all agree. The total loading `qₜ` and component loadings `q i` satisfy
`1 / qₜ = ∑ i, x i / q₀ i (p i)` and `q i = x i * qₜ`. Normalization (`∑ i, x i = 1`) is
encoded by requiring `x i` to be the mole fraction of component `i` in the loadings `q`.

Source: [R. Krishna and J. M. van Baten, *How Reliable Is the Ideal Adsorbed Solution Theory for the
Estimation of Mixture Separation Selectivities in Microporous Crystalline Adsorbents?*
(§2.1, equations (2)–(5) and (7))][krishna-van-baten2021iast] (not read; unverified). -/
def IsIASTSolution {ι : Type*} [Fintype ι] (q₀ : ι → ℝ → ℝ) (f x p : ι → ℝ) (qₜ : ℝ)
    (q : ι → ℝ) : Prop :=
  2 ≤ Fintype.card ι ∧
    (∀ i, x i ∈ Set.Ioc 0 1 ∧ 0 < p i ∧ 0 < q₀ i (p i)) ∧
    (∀ i, ∀ t ∈ Set.Ioc 0 (p i), 0 ≤ q₀ i t) ∧
    (∀ i, IntervalIntegrable (fun t ↦ q₀ i t / t) volume 0 (p i)) ∧
    (∀ i, f i = p i * x i) ∧
    (∀ i j, reducedSpreadingPressure (q₀ i) (p i) = reducedSpreadingPressure (q₀ j) (p j)) ∧
    1 / qₜ = ∑ i, x i / q₀ i (p i) ∧
    (∀ i, q i = x i * qₜ) ∧
    (∀ i, x i = moleFraction q i)

end Domains.Chemistry.Adsorption.IdealAdsorbedSolutionTheory
