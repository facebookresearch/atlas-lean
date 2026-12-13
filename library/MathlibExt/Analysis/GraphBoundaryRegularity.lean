/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey

/-!
# Graph functions for the boundary of an open set

The first coordinates of a point of `ℝⁿ⁺¹`, and the class `Cᵏ` or `C^{k,α}` of a function on `ℝⁿ`
whose graph describes a boundary near a point.

The class `C^{k,α}` is taken globally: at finite order it asks for bounded derivatives up to order
`k` and for `α`-Hölder control of the `k`-th derivative on all of `ℝⁿ`. For a boundary this is no
restriction, since a local graph function can be extended to `ℝⁿ` after shrinking the ball.
-/

@[expose] public section

namespace MathlibExt.Analysis

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E MemHolder)

/-- **The first coordinates.** The point `(x₁, …, xₙ)` of `ℝⁿ` for `x = (x₁, …, xₙ₊₁)` in `ℝⁿ⁺¹`. -/
def firstCoordinates {n : ℕ} (x : E (n + 1)) : E n :=
  WithLp.toLp 2 (fun i : Fin n => x i.castSucc)

/-- **Class of a graph function.** The function `γ : ℝⁿ → ℝ` is `Cᵏ`; if an exponent `α = some a` is
given and `k = r` is finite, `γ` also lies in the Hölder space `MemHolder r a`. For `k = ∞` the
exponent adds nothing. -/
def BoundaryFunctionRegularity {n : ℕ} (k : ℕ∞) (α : Option ℝ)
    (γ : E n → ℝ) : Prop :=
  ContDiff ℝ k γ ∧ ∀ a ∈ α, ∀ r : ℕ, (r : ℕ∞) = k → MemHolder r a γ

end MathlibExt.Analysis
