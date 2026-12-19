/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Harmonic vectors of finite irreducible chains

A real-valued harmonic vector for a finite irreducible stochastic matrix is constant.
No aperiodicity or convergence of the individual matrix powers is needed.
-/

public section

open Matrix

namespace MathlibExt.Probability.FiniteMarkovChainHarmonic

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **Harmonic vectors of a finite irreducible stochastic matrix are constant.** If `P` is
row-stochastic and irreducible and `P *ᵥ f = f`, there is a real number `c` such that
`f x = c` at every state `x`. No aperiodicity assumption is needed.

Choose a maximizer `x` of `f`. Every power of `P` is row-stochastic and still fixes `f`.
For any state `y`, irreducibility gives a positive power with strictly positive entry
from `x` to `y`. If `f y` were strictly less than `f x`, the average in row `x` of that
power would be strictly less than `f x`, a contradiction.

See Levin and Peres, *Markov Chains and Mixing Times*, second edition (2017),
[Lemma 1.16](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf). -/
theorem_wanted exists_const_of_mulVec_eq_self
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) (f : S → ℝ) (hf : P *ᵥ f = f) :
    ∃ c : ℝ, ∀ x : S, f x = c

end MathlibExt.Probability.FiniteMarkovChainHarmonic
