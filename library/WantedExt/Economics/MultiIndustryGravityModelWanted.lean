/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace WantedExt.Economics.MultiIndustryGravityModelWanted

open Filter
open scoped BigOperators Topology

structure GravityModelData (C K : Type*) where
  scaleExponent : K → ℝ
  tradeShare : K → (C → ℝ) → (C → ℝ) → C → C → Option ℝ
  profit : K → (C → ℝ) → (C → ℝ) → C → EReal
  laborEquilibria : K → (C → ℝ) → Set (C → ℝ)
  interior : Set (C → ℝ)
  corner : Set (C → ℝ)
  completeSpecialization : Set (C → ℝ)
  equilibriumWages : Set (C → ℝ)

noncomputable def tradeWeight {C K : Type*} (S : C → K → ℝ)
    (τ : C → C → K → ℝ) (ε α : K → ℝ) (k : K) (w L : C → ℝ)
    (n i : C) : ℝ :=
  S i k * (L i) ^ (α k) * (w i * τ n i k) ^ (-ε k)

noncomputable def tradeDenominator {C K : Type*} [Fintype C]
    (S : C → K → ℝ) (τ : C → C → K → ℝ) (ε α : K → ℝ)
    (k : K) (w L : C → ℝ) (n : C) : ℝ :=
  ∑ l, tradeWeight S τ ε α k w L n l

noncomputable def positiveLaborProfit {C K : Type*} [Fintype C]
    (Lbar : C → ℝ) (β S : C → K → ℝ) (τ : C → C → K → ℝ)
    (ε α : K → ℝ) (k : K) (w L : C → ℝ) (i : C) : ℝ :=
  w i - (1 / L i) * ∑ n,
    (tradeWeight S τ ε α k w L n i / tradeDenominator S τ ε α k w L n) *
      β n k * w n * Lbar n

/-- **Multi-industry gravity model with industry-level economies of scale.**
For finite nonempty countries and industries, assume positive endowments `Lbar`, expenditure
shares `β` summing to one in each country, productivity shifters `S`, and trade elasticities `ε`;
scale elasticities `ψ` are nonnegative. Trade costs satisfy `τ n i k ≥ 1`, `τ i i k = 1`, and
`τ n l k ≤ τ n i k * τ i l k`.

The model consists of `α k = ε k * ψ k`, trade shares, extended-real profits per worker,
industry-equilibrium allocation sets, allocation classifications, and an equilibrium-wage set.
For positive wages and nonnegative labor, write
`a n i = S i k * (L i) ^ (α k) * (w i * τ n i k) ^ (-ε k)` and `D n = ∑ l, a n l`.
The share is `some (a n i / D n)` when `D n > 0`, and `none` otherwise; thus a zero denominator
represents an undefined share. Real powers use `0 ^ 0 = 1` and `0 ^ a = 0` for `a > 0`.
For `L i > 0`, profits are the real value
`w i - (1 / L i) * ∑ n, (a n i / D n) * β n k * w n * Lbar n`.
For `L i = 0`, profits are the limit in `EReal` as the own coordinate tends to zero through
positive values, with every other labor coordinate fixed.

At positive wages, an industry equilibrium has `L i ≥ 0`, `G i ≥ 0`, and
`(L i : EReal) * G i = 0` for every country; extended-real multiplication uses `0 * (±∞) = 0`.
Among nonnegative allocations, interior means every coordinate is positive, corner means some
coordinate is zero, and complete specialization means literally that there is a unique `i`
with `L j = 0` for every `j ≠ i`, without an additional positivity requirement at `i`.
Equilibrium wages are positive wages supporting one equilibrium allocation per industry with
`∑ k, L k i = Lbar i` in every country. Values outside the specified wage and labor domains
are unconstrained.

Source: K. Kucheryavyy, G. Lyn and A. Rodríguez-Clare, "Grounded by gravity: a well-behaved
trade model with industry-level economies of scale", American Economic Journal: Macroeconomics
15(2):372–412 (2023), https://doi.org/10.1257/mac.20190156, equations (10)–(12), Sections I–III.
-/
def_wanted multiIndustryGravityModel (C K : Type*) [Fintype C] [Nonempty C]
    [DecidableEq C] [Fintype K] [Nonempty K]
    (Lbar : C → ℝ) (β S : C → K → ℝ) (τ : C → C → K → ℝ) (ε ψ : K → ℝ)
    (hLbar : ∀ i, 0 < Lbar i) (hβ : ∀ n k, 0 < β n k)
    (hβsum : ∀ n, ∑ k, β n k = 1) (hS : ∀ i k, 0 < S i k)
    (hε : ∀ k, 0 < ε k) (hψ : ∀ k, 0 ≤ ψ k)
    (hτ : ∀ n i k, 1 ≤ τ n i k) (hτdomestic : ∀ i k, τ i i k = 1)
    (hτtriangle : ∀ n i l k, τ n l k ≤ τ n i k * τ i l k) :
    {m : GravityModelData C K //
      (∀ k, m.scaleExponent k = ε k * ψ k) ∧
      (∀ k w L, (∀ i, 0 < w i) → (∀ i, 0 ≤ L i) → ∀ n i,
        m.tradeShare k w L n i =
          if 0 < tradeDenominator S τ ε m.scaleExponent k w L n then
            some (tradeWeight S τ ε m.scaleExponent k w L n i /
              tradeDenominator S τ ε m.scaleExponent k w L n)
          else none) ∧
      (∀ k w L, (∀ i, 0 < w i) → (∀ i, 0 ≤ L i) → ∀ i, 0 < L i →
        m.profit k w L i =
          (positiveLaborProfit Lbar β S τ ε m.scaleExponent k w L i : EReal)) ∧
      (∀ k w L, (∀ i, 0 < w i) → (∀ i, 0 ≤ L i) → ∀ i, L i = 0 →
        Tendsto (fun t : ℝ =>
          (positiveLaborProfit Lbar β S τ ε m.scaleExponent k w
            (Function.update L i t) i : EReal))
          (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (m.profit k w L i))) ∧
      (∀ k w, (∀ i, 0 < w i) →
        m.laborEquilibria k w = {L | ∀ i,
          0 ≤ L i ∧ 0 ≤ m.profit k w L i ∧ (L i : EReal) * m.profit k w L i = 0}) ∧
      m.interior = {L | ∀ i, 0 < L i} ∧
      m.corner = {L | (∀ i, 0 ≤ L i) ∧ ∃ i, L i = 0} ∧
      m.completeSpecialization =
        {L | (∀ i, 0 ≤ L i) ∧ ∃! i, ∀ j, j ≠ i → L j = 0} ∧
      m.equilibriumWages = {w | (∀ i, 0 < w i) ∧
        ∃ L : K → C → ℝ, (∀ k, L k ∈ m.laborEquilibria k w) ∧
          ∀ i, ∑ k, L k i = Lbar i}}

end WantedExt.Economics.MultiIndustryGravityModelWanted
