/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.InteractingCompartments
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Recurrence and the stationary law for reactions in interacting compartments

The target is the three-part theorem on the ATLAS page *Recurrence and stationary law of
reaction networks within interacting compartments*. It concerns the full state spaces, not
just the communicating class seen from a particular initial distribution. In particular,
explosion is possible if it has positive probability from **some** starting state.

We use the generic jump–hold construction for a countable space with finite rate measures.
At zero total rate it inserts self-loops of rate one. This counts an absorbing state as
positive recurrent and avoids a division by zero in the holding times.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open MathlibExt.Biology.Dynamics StochasticCRNNonExplosion StochasticCRNRegeneration
open MathlibExt.Probability.LogisticBranching
open Domains.Biology.Dynamics.InteractingCompartments
open scoped ENNReal NNReal

namespace WantedExt.Biology.InteractingCompartments

/-- **Reaction networks within interacting compartments.** Run the mass-action system `N`
with nonnegative rate constants `k` independently in each compartment. Arrivals at rate
`κ.inflow` carry law `μ`; exits and content-conserving fissions with law `split` occur at
`κ.exit` and `κ.fission` per compartment, and coagulation at `κ.merge` per unordered pair.

* Both the ordered chain and the histogram chain are explosive exactly when the chemistry is.
* With no explosion and positive exit rate, in either representation a state is recurrent
  (respectively positive recurrent) exactly if reachable from the empty population and its
  size is recurrent (respectively positive recurrent) for the compartment count chain.
* With non-explosive chemistry, positive exit rate and neither fission nor coagulation, the
  histogram has a unique stationary law. Its mass at `n` is the product over occupied content
  values of `α(x) ^ nₓ / nₓ!`, times `exp(-r) r ^ n.card` for `r = κ.inflow / κ.exit`.
  Here `α` mixes the chemistry started from `μ` over an independent exponential age of rate
  `κ.exit`, with density `κ.exit * exp(-κ.exit * t)` on nonnegative times. The size has the
  Poisson law of mean `r`; given size `m`, the histogram counts `m` independent samples from
  `α`. The joint law on each size slice avoids conditioning on a null event at zero inflow.

Source: ATLAS, *Recurrence and stationary law of reaction networks within interacting
compartments* (Model and Theorem, items 1–3), citing [D. F. Anderson and A. S. Howells,
*Stochastic reaction networks within interacting compartments*, Bulletin of Mathematical
Biology 85(10) (2023), 87
(Theorems 3.3, 4.5, 4.6, 4.8, 4.9 and 5.1) (not read; unverified)][anderson2023compartments]. -/
theorem_wanted recurrence_and_stationary_law {d : ℕ} {ρ : Type*} [Fintype ρ]
    (N : ComplexBalanced.ReactionNetwork (Fin d) ρ) (k : ρ → ℝ) (hk : ∀ r, 0 ≤ k r)
    (κ : Rates) (μ : PMF (Content d)) (split : SplitLaw d) :
    let M := massAction N k hk
    let single := ∀ x, ∀ᵐ ω ∂M.inputMeasure, Tendsto (M.jumpTime x ω) atTop atTop
    let coarse := coarseRates κ M μ split
    let full := orderedRates κ M μ split
    let count := countRates κ
    (¬ Nonexplosive coarse ↔ ¬ single) ∧ (¬ Nonexplosive full ↔ ¬ single) ∧
    (Nonexplosive coarse → 0 < κ.exit →
      (∀ n, (RecurrentAt coarse n ↔
          0 < hitProb (jumpPMF coarse) n 0 ∧ RecurrentAt count n.card) ∧
        (PositiveRecurrentAt coarse n ↔
          0 < hitProb (jumpPMF coarse) n 0 ∧ PositiveRecurrentAt count n.card)) ∧
      (∀ xs, (RecurrentAt full xs ↔
          0 < hitProb (jumpPMF full) xs [] ∧ RecurrentAt count xs.length) ∧
        (PositiveRecurrentAt full xs ↔
          0 < hitProb (jumpPMF full) xs [] ∧ PositiveRecurrentAt count xs.length))) ∧
    (single → κ.fission = 0 → κ.merge = 0 → 0 < κ.exit →
      let r := κ.inflow / κ.exit
      let P := fun (x : Content d) (t : ℝ) =>
        (μ.toMeasure.prod M.inputMeasure) {ω | M.path ω.1 ω.2 t = x}
      ∃ (α : PMF (Content d)) (π : PMF (Multiset (Content d))),
        (∀ x, α x = ∫⁻ t, P x t ∂expMeasure κ.exit) ∧
        Stationary coarse π ∧ (∀ ν, Stationary coarse ν → ν = π) ∧
        (∀ n, π n = (∏ x ∈ n.toFinset, α x ^ n.count x / (n.count x).factorial) *
          ENNReal.ofReal (Real.exp (-(r : ℝ))) * (r : ℝ≥0∞) ^ n.card) ∧
        π.toMeasure.map Multiset.card = poissonMeasure r ∧
        ∀ m : ℕ, π.toMeasure.restrict {n | n.card = m} =
          poissonMeasure r {m} • (Measure.pi fun _ : Fin m => α.toMeasure).map
            (fun xs : Fin m → Content d => (List.ofFn xs : Multiset _)))

end WantedExt.Biology.InteractingCompartments
