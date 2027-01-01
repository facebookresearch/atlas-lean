/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.MotionPlanning.SignInvariantRegions

namespace CSLibExtTest.Planning.MotionPlanning

open Cslib.Planning.MotionPlanning.RationalPolynomialPredicate

variable {n : ℕ}

-- The two tests of p require only one sign, even when one test is negated.
example (p q : MvPolynomial (Fin n) ℚ) :
    Internal.atomPolynomials (((atom p .lt).or (atom q .eq)).and (atom p .ge).not) = {p, q} := by
  ext r
  simp only [Internal.atomPolynomials, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
  tauto

-- The equality case works even when the polynomial vanishes on the whole region.
example (P : Finpartition (Set.univ : Set (Fin n → ℝ))) (hc : ∀ R ∈ P.parts, IsConnected R)
    {R : Set (Fin n → ℝ)} (hR : R ∈ P.parts) {s : Fin n → ℝ} (hs : s ∈ R) :
    ∀ x ∈ R, eval x (atom 0 .eq) ↔ eval s (atom 0 .eq) := by
  apply eval_iff_of_signInvariant _ P hc _ hR hs
  simp [Internal.atomPolynomials]

end CSLibExtTest.Planning.MotionPlanning
