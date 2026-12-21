/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HegselmannKrause

/-!
# Tests for synchronous Hegselmann–Krause opinion dynamics
-/

@[expose] public section

open MathlibExt.Probability.Networks WantedExt.Dynamics.HegselmannKrause

namespace MathlibExtTest.Dynamics.HegselmannKrause

/-- The trajectory starts at the initial profile. -/
example {n d : ℕ} [NeZero n] [NeZero d] (ε : ℝ) (hε : 0 < ε)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    (hegselmann_krause_opinion ε hε x₀).1 0 = x₀ :=
  (hegselmann_krause_opinion ε hε x₀).2.1

/-- The first step is one DeGroot step with the confidence weights of the initial profile. -/
example {n d : ℕ} [NeZero n] [NeZero d] (ε : ℝ) (hε : 0 < ε)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin d) :
    (hegselmann_krause_opinion ε hε x₀).1 1 i k =
      degrootOpinion (confidenceWeights ε x₀) (fun j => x₀ j k) 1 i := by
  rw [(hegselmann_krause_opinion ε hε x₀).2.2 0 i k, (hegselmann_krause_opinion ε hε x₀).2.1]

/-- Every agent lies in its own confidence neighbourhood. -/
example {n d : ℕ} (ε : ℝ) (hε : 0 < ε) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    i ∈ confidenceNeighbors ε x i := by
  simp [confidenceNeighbors, hε.le]

end MathlibExtTest.Dynamics.HegselmannKrause
