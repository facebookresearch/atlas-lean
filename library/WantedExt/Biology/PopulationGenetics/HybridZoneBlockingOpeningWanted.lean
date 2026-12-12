/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HybridZoneBlockingOpening

/-!
# Blocking and invasion for the deterministic Allen–Cahn equation

These are the four deterministic propagation estimates. The separate stochastic theorems use a
spatial reproduction process; the deterministic conclusions below do not assert those results.
-/

@[expose] public section

namespace HybridZone

open Set
open scoped ContDiff

/-- In dimension `n + 1 ≥ 2`, take `ν > 0` and narrow radius `0 < r₀ < min (n/ν) R₀`.
Fix **any** cap radius `r₀ < r < R₀` and natural `k`. There exist `ε₀, M > 0` such that
for all `0 < ε < ε₀`, any `[0,1]`-valued solution of (ACε) on this isthmus with reflecting
walls and initial step `1{x₀ ≥ 0}` satisfies `u(t,x) ≤ ε^k` at every time `t ≥ 0` and every
point of the isthmus whose signed Euclidean distance to the cap is at most `-M ε |log ε|`.
The sign is negative towards axial minus infinity. The cap radius need not be subcritical.

Sources: Etheridge, Gooding and Letter, *On the effects of a wide opening in the domain of the
(stochastic) Allen-Cahn equation and the motion of hybrid zones*, doi:10.1214/22-EJP888;
arXiv:2204.00316v1, §1.1, Theorem 1.6. -/
public theorem_wanted isthmus_blocking {n : ℕ} (hn : 1 ≤ n) {ν r₀ R₀ r : ℝ} (hν : 0 < ν)
    (h₀ : 0 < r₀) (hcrit : r₀ < min (n / ν) R₀) (hr : r ∈ Ioo r₀ R₀) (k : ℕ) :
    ∃ ε₀ > 0, ∃ M > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → Space n → ℝ,
      IsOpeningSolution (isthmus n r₀ R₀) ε ν u → ∀ t ≥ 0, ∀ x ∈ isthmus n r₀ R₀,
        signedCapDistance (isthmus n r₀ R₀) r x ≤ -M * ε * |Real.log ε| → u t x ≤ ε ^ k

/-- In dimension `n + 1 ≥ 2`, suppose `ν > 0` and the isthmus radii satisfy
`n/ν < r₀ < R₀`. For each axial coordinate `a` there is `T > 0` such that, for every point
`x` of the isthmus on that slice and every tolerance `δ > 0`, there is `ε₀ > 0` such that
for every `0 < ε < ε₀`, every `[0,1]`-valued (ACε) solution with reflecting walls and initial
step `1{x₀ ≥ 0}` satisfies `1 - δ ≤ u(t,x)` at all `t ≥ T`.

Sources: Etheridge, Gooding and Letter, doi:10.1214/22-EJP888; arXiv:2204.00316v1, §1.1,
Theorem 1.7 (the time is denoted by `t̂(x₁,R₀,r₀)`). -/
public theorem_wanted isthmus_invasion {n : ℕ} (hn : 1 ≤ n) {ν r₀ R₀ : ℝ} (hν : 0 < ν)
    (hcrit : (n : ℝ) / ν < r₀) (hR : r₀ < R₀) (a : ℝ) :
    ∃ T > 0, ∀ x ∈ isthmus n r₀ R₀, x 0 = a → ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ u : ℝ → Space n → ℝ, IsOpeningSolution (isthmus n r₀ R₀) ε ν u →
        ∀ t ≥ T, 1 - δ ≤ u t x

/-- In dimension `n + 1 ≥ 2`, let `ν,H > 0` and `h : ℝ → ℝ` be positive and `C¹`.
Suppose the infimum over `z > 0` of `H + h(z) - (n/ν) h'(z)/sqrt(1+h'(z)²)` is negative.
For each natural `k`, there are `a < 0` and `ε₀,M > 0` such that for every `0 < ε < ε₀`,
every `[0,1]`-valued solution of (ACε) on the widening of radius `H + h(-x₀)`, with reflecting
walls and initial step `1{x₀ ≥ 0}`, satisfies `u(t,x) ≤ ε^k` for all `t ≥ 0` and all points
of the widening with `x₀ ≤ a - M ε |log ε|`.

Sources: Etheridge, Gooding and Letter, doi:10.1214/22-EJP888; arXiv:2204.00316v1, §1.1,
Theorem 1.9, equation (7). -/
public theorem_wanted widening_blocking {n : ℕ} (hn : 1 ≤ n) {ν H : ℝ} {h : ℝ → ℝ}
    (hν : 0 < ν) (hH : 0 < H) (hh : ∀ z, 0 < h z) (hC : ContDiff ℝ 1 h)
    (hm : openingMargin n ν H h < 0) (k : ℕ) :
    ∃ a < 0, ∃ ε₀ > 0, ∃ M > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ u : ℝ → Space n → ℝ,
      IsOpeningSolution (widening n H h) ε ν u → ∀ t ≥ 0, ∀ x ∈ widening n H h,
        x 0 ≤ a - M * ε * |Real.log ε| → u t x ≤ ε ^ k

/-- In dimension `n + 1 ≥ 2`, let `ν,H > 0` and `h : ℝ → ℝ` be positive and `C¹`.
Suppose the infimum over `z > 0` of `H + h(z) - (n/ν) h'(z)/sqrt(1+h'(z)²)` is positive.
For each axial coordinate `a` there is `T > 0` such that for any point `x` on that slice of
the widening of radius `H + h(-x₀)` and any `δ > 0`, there is `ε₀ > 0` such that every
`[0,1]`-valued solution of (ACε) with reflecting walls and the initial step `1{x₀ ≥ 0}`
satisfies `1 - δ ≤ u(t,x)` whenever `0 < ε < ε₀` and `t ≥ T`.

Sources: Etheridge, Gooding and Letter, doi:10.1214/22-EJP888; arXiv:2204.00316v1, §1.1,
Theorem 1.10, equation (8). -/
public theorem_wanted widening_invasion {n : ℕ} (hn : 1 ≤ n) {ν H : ℝ} {h : ℝ → ℝ}
    (hν : 0 < ν) (hH : 0 < H) (hh : ∀ z, 0 < h z) (hC : ContDiff ℝ 1 h)
    (hm : 0 < openingMargin n ν H h) (a : ℝ) :
    ∃ T > 0, ∀ x ∈ widening n H h, x 0 = a → ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ u : ℝ → Space n → ℝ, IsOpeningSolution (widening n H h) ε ν u →
        ∀ t ≥ T, 1 - δ ≤ u t x

end HybridZone
