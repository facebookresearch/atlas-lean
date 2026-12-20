/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NondivergenceFormElliptic

/-!
# Tests for nondivergence-form uniformly elliptic operators

The identity coefficients `aⁱʲ = δⁱʲ` satisfy the ellipticity inequality with `θ = 1`, and a
uniformly elliptic operator has a positive ellipticity constant.
-/

namespace MathlibExt.Analysis.PDE.NondivergenceFormElliptic

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- With `aⁱʲ = δⁱʲ` and `θ = 1`, the ellipticity inequality holds, with equality. -/
example (n : ℕ) (ξ : Fin n → ℝ) :
    (1 : ℝ) * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ξ i * ξ j := by
  apply le_of_eq
  simp [ite_mul, sq]

/-- A uniformly elliptic operator has a positive ellipticity constant. -/
example (n : ℕ) (U : Set (E n)) (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ)
    (c : E n → ℝ) (θ : ℝ) (L : (E n → ℝ) → E n → ℝ) (h : IsUniformlyElliptic n U a b c θ L) :
    0 < θ :=
  h.2.1

end MathlibExt.Analysis.PDE.NondivergenceFormElliptic
