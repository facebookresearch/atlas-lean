/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.ScalarConservationLaw

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.ScalarConservationLawWanted

-- The test domain is cut out by the time coordinate, which comes first.
example (T : ℝ) (z : E 2) : z ∈ spacetimeTestDomain T ↔ z 0 < T :=
  Iff.rfl

-- An integral weak solution has a locally Lipschitz flux.
example {n : ℕ} {T : ℝ} {F : ℝ → E n} {u₀ : E n → ℝ} {u : E n → ℝ → ℝ}
    (h : IsIntegralWeakSolution T F u₀ u) : LocallyLipschitz F :=
  h.1

-- A classical `C¹` solution attains its initial data.
example {n : ℕ} {T : ℝ} {F : ℝ → E n} {u₀ : E n → ℝ} {u : E n → ℝ → ℝ}
    (h : IsClassicalC1Solution T F u₀ u) (x : E n) : u x 0 = u₀ x :=
  h.2.2.1 x
