/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion

/-!
# Complex-balanced stochastic mass-action systems are non-explosive

Every complex-balanced stochastic mass-action reaction network with positive rate constants is
non-explosive from every initial state (Anderson–Cappelletti–Koyama–Kurtz 2018, Theorem 3):
the product-form Poisson weight times the holding rate is a finite, everywhere-positive invariant
measure of the embedded jump kernel (`StochasticCRNRegeneration`), so the generic countable-state
invariant-measure non-explosion criterion
`JumpHoldNonExplosion.ae_tendsto_jumpTime_of_invariant` applies directly.

## References

* D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, *Non-explosivity of stochastically
  modeled reaction networks that are complex balanced*, Bull. Math. Biol. 80 (2018) 2561–2579,
  Theorem 3 (arXiv:1708.09356).
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.Dynamics.StochasticCRNStationaryNonExplosion

open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Complex-balanced stochastic mass-action systems are non-explosive** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 3). Let `N` have finitely many species and reactions, let all rate
constants `κ r` be positive, and suppose the deterministic mass-action system is complex balanced
(`N.IsComplexBalanced κ c`) at some `c` with all entries positive. Then the stochastic
mass-action chain `massAction N κ` (`StochasticCRNRegeneration.massAction`, with absorbing
states padded by a rate-`1` fictitious self-loop) is non-explosive from every initial state `x₀`:
almost surely under its step law `inputMeasure`, its jump times `jumpTime x₀` tend to infinity.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Theorem 3. -/
theorem ae_tendsto_jumpTime_of_isComplexBalanced (N : ReactionNetwork S ρ)
    {κ : ρ → ℝ} (hκ : ∀ r, 0 < κ r) {c : S → ℝ} (hc : ∀ s, 0 < c s)
    (hcb : N.IsComplexBalanced κ c) (x₀ : S → ℕ) :
    ∀ᵐ ω ∂(massAction N κ fun r => (hκ r).le).inputMeasure,
      Tendsto ((massAction N κ fun r => (hκ r).le).jumpTime x₀ ω) atTop atTop := by
  set M := massAction N κ fun r => (hκ r).le
  have hc0 : ∀ s, 0 ≤ c s := fun s => (hc s).le
  exact ae_tendsto_jumpTime_of_invariant (P := M.jumpPMF) (q := M.holdRate)
    M.holdRate_pos
    (μ := fun x => ENNReal.ofReal (SystemsBiology.poissonWeight c x) *
      ENNReal.ofReal (M.holdRate x))
    (tsum_poissonWeight_mul_holdRate_mul_jumpPMF N _ hcb hc0)
    (tsum_ofReal_poissonWeight_mul_holdRate_ne_top N _ hc0)
    (mul_ne_zero (ENNReal.ofReal_pos.2 (StochasticCRNErgodicity.poissonWeight_pos hc x₀)).ne'
      (ENNReal.ofReal_pos.2 (M.holdRate_pos x₀)).ne')

end Domains.Biology.Dynamics.StochasticCRNStationaryNonExplosion
