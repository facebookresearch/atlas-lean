/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MixedNashExistence

/-!
# Finite-game payoff computations

When every player uses a point mass, the expected payoff selects the associated pure-profile
entry. This is the pure-profile case of the mixed expected-payoff formula.

## References

* Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research
  28(3) (2003), 424–432, §2 (expected payoff of a mixed profile).
-/

public section

namespace MathlibExt.GameTheory.MixedNashExistence

open Convexity Finset

/-- **Expected payoff at a pure profile.** In a finite game with real payoffs, when every player
plays the point mass at their action in `s`, player `i`'s expected payoff is the table entry
`c i s`. -/
theorem expectedPayoff_single {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ j, Fintype (A j)] (c : ι → (∀ j, A j) → ℝ) (s : ∀ j, A j) (i : ι) :
    expectedPayoff c (fun j => StdSimplex.single (s j)) i = c i s := by
  classical
  unfold expectedPayoff
  rw [sum_eq_single s]
  · simp [StdSimplex.weights_single]
  · intro t _ hts
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hts
    rw [prod_eq_zero (mem_univ j), zero_mul]
    simp [StdSimplex.weights_single, Finsupp.single_eq_of_ne hj]
  · simp

end MathlibExt.GameTheory.MixedNashExistence
