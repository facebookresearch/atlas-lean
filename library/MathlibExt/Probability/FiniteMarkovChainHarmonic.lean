/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# Harmonic vectors of finite irreducible chains

A real-valued harmonic vector for a finite irreducible stochastic matrix is constant.
No aperiodicity or convergence of the individual matrix powers is needed.

## Main results

* `MathlibExt.Probability.FiniteMarkovChainHarmonic.exists_const_of_mulVec_eq_self`: if `P` is
  row-stochastic and irreducible, every `f` with `P *ᵥ f = f` is constant.

## Implementation notes

The state space may be empty, where the claim holds trivially. Otherwise fix a state `r`.
Irreducibility gives, from every state, a positive power of `P` with a positive entry towards `r`,
and the maximum principle for a state reached from every state,
`MathlibExt.Probability.AbelResolvent.eq_of_mulVec_eq_self_of_reachable`, then gives `f x = f r`
for every state `x`.
-/

public section

open Matrix

namespace MathlibExt.Probability.FiniteMarkovChainHarmonic

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Harmonic vectors of a finite irreducible stochastic matrix are constant.** If `P` is
row-stochastic and irreducible and `P *ᵥ f = f`, there is a real number `c` such that
`f x = c` at every state `x`. No aperiodicity assumption is needed.

Choose a maximizer `x` of `f`. Every power of `P` is row-stochastic and still fixes `f`.
For any state `y`, irreducibility gives a positive power with strictly positive entry
from `x` to `y`. If `f y` were strictly less than `f x`, the average in row `x` of that
power would be strictly less than `f x`, a contradiction.

See Levin and Peres, *Markov Chains and Mixing Times*, second edition (2017),
[Lemma 1.16](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf). -/
theorem exists_const_of_mulVec_eq_self
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) (f : S → ℝ) (hf : P *ᵥ f = f) :
    ∃ c : ℝ, ∀ x : S, f x = c := by
  rcases isEmpty_or_nonempty S with _ | ⟨⟨r⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  refine ⟨f r, fun x => AbelResolvent.eq_of_mulVec_eq_self_of_reachable hP (fun i => ?_) hf x⟩
  obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).1 hirr i r
  exact ⟨k, hk⟩

end MathlibExt.Probability.FiniteMarkovChainHarmonic
