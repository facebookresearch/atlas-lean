/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.RCLike.Basic

/-!
# Separation and nonvanishing of polynomials

For a subset `X` of `ℝ` or `ℂ`, the functions `x ↦ p(x)` on `X` given by one-variable polynomials
`p` separate the points of `X` (the polynomial `X` already does) and have no common zero on `X`
(the constant polynomial `1` is nonzero everywhere). These are two of the hypotheses of the
Stone–Weierstrass theorem for the polynomial functions.

Source: Jiří Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, v6.3, §11.7,
Example 11.7.8.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Separation and nonvanishing of polynomials.** Let `𝕜` be `ℝ` or `ℂ` and let `X ⊆ 𝕜`. The
family of functions `X → 𝕜`, `x ↦ p(x)`, for one-variable polynomials `p` over `𝕜`, separates the
points of `X`, and it has no common zero on `X`: for every `x ∈ X` some polynomial is nonzero
at `x`.

Source: Jiří Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, v6.3, §11.7,
Example 11.7.8. -/
public theorem polynomial_separatesPoints_and_no_common_zero {𝕜 : Type*} [RCLike 𝕜]
    (X : Set 𝕜) :
    Set.SeparatesPoints (Set.range fun (p : Polynomial 𝕜) (x : X) => p.eval (x : 𝕜)) ∧
      ∀ x : X, ∃ p : Polynomial 𝕜, p.eval (x : 𝕜) ≠ 0 :=
  ⟨fun x y hxy => ⟨_, ⟨Polynomial.X, rfl⟩, by simpa using Subtype.coe_injective.ne hxy⟩,
    fun _ => ⟨1, by simp⟩⟩

end

end MetaMathlibExt
