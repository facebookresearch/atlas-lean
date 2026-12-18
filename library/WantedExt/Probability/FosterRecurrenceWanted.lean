/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Kernel.Irreducible
public import MathlibExt.Probability.MarkovChain.FosterRecurrence

/-!
# Foster's recurrence criterion

The criterion uses finite sublevel sets of a Lyapunov function and a nonpositive drift
outside a finite exceptional set. The conclusion is almost-sure positive-time return to
any starting state of the irreducible chain.

## References

* P. J. Fitzsimmons, [*Foster–Liapunov criterion*](https://mathweb.ucsd.edu/~pfitz/downloads/courses/spring12/math280c/foster.pdf),
  Math 280C, Spring 2012, Theorem 1, p. 2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MarkovChainRecurrence

/-- **Foster's recurrence criterion.** An irreducible Markov chain on a countable state space
with measurable singletons is recurrent if a nonnegative function has finite sublevel sets at
all positive levels and its one-step expectation is at most its present value outside a finite
set. No drift inequality is required at states in the exceptional set. -/
theorem_wanted foster_recurrent {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (irreducible : Kernel.IsIrreducible Measure.count κ) (exceptional : Finset S) (f : S → ℝ≥0)
    (drift : ∀ x ∉ exceptional, stepMean κ f x ≤ (f x : ℝ≥0∞))
    (finite_sublevels : ∀ r : ℝ≥0, 0 < r → {x : S | f x ≤ r}.Finite) : IsRecurrent κ

end MarkovChainRecurrence
