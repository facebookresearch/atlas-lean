/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.DownstreamDisjointness

/-! # Boundary tests for reachability of a finite-state Markov chain -/

@[expose] public section

open ProbabilityTheory ProbabilityTheory.RootReconstruction

-- Distinct states in the two-state zero-rate chain cannot reach one another.
example : (1 : Fin 2) ∉ reachableStates (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  rintro ⟨t, -, ht⟩
  simp [ctmcTransition] at ht
