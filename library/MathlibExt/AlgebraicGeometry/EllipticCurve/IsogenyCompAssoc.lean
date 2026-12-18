/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.IsogenyDegree

/-!
# Composition of isogenies is associative

`WeierstrassCurve.Isogeny.comp_assoc`.
-/

@[expose] public section

namespace WeierstrassCurve.Isogeny

attribute [local instance high] Affine.instDecidableEqFunctionField

variable {F : Type*} [Field F] {W₁ W₂ W₃ W₄ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
  [W₃.IsElliptic] [W₄.IsElliptic]

/-- **Composition of isogenies is associative.** For isogenies `φ : W₁ → W₂`, `ψ : W₂ → W₃` and
`χ : W₃ → W₄` of elliptic curves over a field, `(χ ∘ ψ) ∘ φ = χ ∘ (ψ ∘ φ)`: for nonzero `φ, ψ` the
composite substitutes rational maps, and the pullbacks compose
(`WeierstrassCurve.Isogeny.pullback_comp`). -/
theorem comp_assoc (χ : Isogeny W₃ W₄) (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by
  by_cases hφ : φ = 0
  · subst hφ; rw [comp_zero, comp_zero, comp_zero]
  by_cases hψ : ψ = 0
  · subst hψ; rw [comp_zero, zero_comp, zero_comp, comp_zero]
  refine ext ?_
  rw [comp_point _ hφ, comp_point _ hψ, comp_point _ (comp_ne_zero hψ hφ), Affine.Point.map_map,
    pullback_comp hψ hφ]

end WeierstrassCurve.Isogeny
