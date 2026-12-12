/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Privacy.Basic
public import CSLibExt.Crypto.Privacy.Renyi
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Zero-concentrated differential privacy

The Rényi privacy curve and its equivalent privacy-loss moment characterization.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy

/-- A probability mechanism is `ρ`-zero-concentrated differentially private when `ρ ≥ 0`
and its Rényi divergence is at most `ρ * α` on every ordered neighbouring pair, for every
real `α > 1` (Bun and Steinke, *Concentrated Differential Privacy: Simplifications,
Extensions, and Lower Bounds*, TCC 2016, arXiv:1605.02065, Definitions 1.1 and 1.2).
The divergence in `RenyiDifferentiallyPrivate` is infinite without absolute continuity.
Bun and Steinke, Definition 1.1, take datasets differing in one entry and define `ρ`-zCDP as
`(0, ρ)`-zCDP; here the neighbouring relation `Adj` is a parameter. -/
def ZeroConcentratedDifferentiallyPrivate {X Ω : Type*} [MeasurableSpace Ω]
    (Adj : X → X → Prop) (M : X → Measure Ω) [∀ x, IsProbabilityMeasure (M x)]
    (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ α : ℝ, 1 < α → RenyiDifferentiallyPrivate Adj M α (ρ * α)

/-- **Privacy-loss characterization of zCDP.** For probability mechanisms on row datasets,
`ρ`-zCDP is equivalent to `0 ≤ ρ` together with absolute continuity and
`E[exp ((α - 1) * Z)] ≤ exp ((α - 1) * α * ρ)` for every ordered neighbouring pair and
every real `α > 1`, where `Z = llr (M S) (M S')` is sampled under `M S`
(Bun and Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
Lower Bounds*, TCC 2016, arXiv:1605.02065, Definitions 1.1, 1.2 and 2.1).
Here `hammingAdj S S'` together with `S ≠ S'` means exactly one differing entry.
Probability normalization is explicit. Absolute continuity preserves the infinite-divergence
case, and a nonnegative extended integral represents the expectation even when it diverges.
The bound is the Gaussian moment bound with mean `ρ` and variance `2 * ρ` only on this
one-sided range; no condition at negative moment parameters is asserted. -/
public theorem_wanted zeroConcentratedDifferentiallyPrivate_iff_privacyLossMoment
    {X Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : (Fin n → X) → Measure Ω) [∀ S, IsProbabilityMeasure (M S)] (ρ : ℝ) :
    ZeroConcentratedDifferentiallyPrivate
        (fun S S' ↦ hammingAdj S S' ∧ S ≠ S') M ρ ↔
      0 ≤ ρ ∧ ∀ ⦃S S' : Fin n → X⦄, hammingAdj S S' → S ≠ S' →
        M S ≪ M S' ∧ ∀ α : ℝ, 1 < α →
          (∫⁻ y, ENNReal.ofReal (Real.exp ((α - 1) * llr (M S) (M S') y)) ∂M S) ≤
            ENNReal.ofReal (Real.exp ((α - 1) * α * ρ))

end Cslib.Crypto.Privacy
