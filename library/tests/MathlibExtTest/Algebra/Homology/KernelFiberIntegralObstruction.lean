/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberObstructionNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero integral endpoint-fiber lifting obstruction

Use the short complex `V --0→ V --0→ V` for the integer rank-one module
`V`. A row endomorphism acts on the middle object by multiplication by
two and on both endpoint objects by the identity. In the zero-endpoint
fiber, the identity middle map has no preimage under this row map,
since its value at one would require solving `2x=1` in the integers.
Its kernel-Hom obstruction class is therefore nonzero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KernelFiberIntegralObstruction

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

abbrev C := ModuleCat.{0} ℤ
abbrev V : C := ModuleCat.of ℤ ℤ

/-- The short complex has both maps zero.

\(S=(V\xrightarrow0 V\xrightarrow0 V)\).

Source: derived here. -/
def row : ShortComplex C := ShortComplex.mk (0 : V ⟶ V) 0 (by simp)

/-- Twice the identity is the middle row action.

\(d=1_V+1_V\).

Source: derived here. -/
def twice : V ⟶ V := 𝟙 V + 𝟙 V

/-- The row map has identity endpoints and twice the identity in the middle.

\(\phi=(1_V,2\,1_V,1_V)\).

Source: derived here. -/
def rowMap : row ⟶ row := ShortComplex.homMk (𝟙 V) twice (𝟙 V) (by simp [row]) (by simp [row])

/-- The zero middle map is a base of the zero-endpoint fiber.

\(b=0\in\operatorname{Fiber}_S(V,0)\).

Source: derived here. -/
def base : row.endpointFiber (0 : V ⟶ V) := ⟨0, by simp [row]⟩

/-- The identity middle map is a target point over the transformed zero endpoint.

\(z=1_V\in\operatorname{Fiber}_S(V,0\star1_V)\).

Source: derived here. -/
def target : row.endpointFiber ((0 : V ⟶ V) ≫ rowMap.τ₃) := ⟨𝟙 V, by simp [row, rowMap]⟩

/-- No middle map followed by twice the identity is the identity.

\(\nexists f:V\to V,\ f\star2\,1_V=1_V\).

Source: derived here. -/
theorem twice_no_preimage_identity : ¬ ∃ f : V ⟶ V, f ≫ twice = 𝟙 V := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun k : V ⟶ V => k.hom (1 : ℤ)) hf
  change f.hom (1 : ℤ) + f.hom (1 : ℤ) = 1 at h
  omega

/-- The target fiber point has no row-map lift.

\(\nexists x,\ \phi_*(x)=z\).

Source: derived here. -/
theorem target_not_lifted : ¬ ∃ x : row.endpointFiber (0 : V ⟶ V),
    endpointFiberRowMap rowMap x = target := by
  rintro ⟨x, hx⟩
  apply twice_no_preimage_identity
  refine ⟨x.val, ?_⟩
  exact congrArg Subtype.val hx

/-- The target has a nonzero kernel-Hom quotient obstruction.

\(o_b(z)\ne0\).

Source: derived here. -/
theorem target_obstruction_ne_zero : kernelFiberLiftObstruction rowMap V base target ≠ 0 := by
  intro h
  exact target_not_lifted ((kernelFiberLiftObstruction_eq_zero_iff rowMap V base target).mp h)

end KernelFiberIntegralObstruction
