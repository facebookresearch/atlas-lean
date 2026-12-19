/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberObstruction
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# A nonzero Mod4 obstruction and a lifted scalar-two point

For the short complex with both maps zero on the rank-one `ZMod 4`
module, let the row morphism have identity endpoints and middle
component multiplication by two. The identity middle point has no
fiber lift and gives a nonzero kernel-Hom obstruction class. The
scalar-two middle point is lifted by the identity and has zero
obstruction. This separates zero and nonzero classes using the same
row and kernel-Hom range.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace KernelFiberModFourObstruction

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

abbrev R := ZMod 4
abbrev C := ModuleCat.{0} R
abbrev V : C := ModuleCat.of R R

/-- Both short-complex maps are zero.

\(S=(V\xrightarrow0V\xrightarrow0V)\).

Source: derived here. -/
def row : ShortComplex C := ShortComplex.mk (0 : V ⟶ V) 0 (by simp)

/-- The middle coefficient is multiplication by two.

\(d(x)=2x\).

Source: derived here. -/
def twice : V ⟶ V := ModuleCat.ofHom ((2 : R) • LinearMap.id)

/-- The row map has identity endpoints and middle coefficient two.

\(\phi=(1_V,2\,1_V,1_V)\).

Source: derived here. -/
def rowMap : row ⟶ row := ShortComplex.homMk (𝟙 V) twice (𝟙 V) (by simp [row]) (by simp [row])

/-- Zero is the chosen base of the zero-endpoint fiber.

\(b=0\in\operatorname{Fiber}_S(V,0)\).

Source: derived here. -/
def base : row.endpointFiber (0 : V ⟶ V) := ⟨0, by simp [row]⟩

/-- The identity middle map is a target point of the zero-endpoint fiber.

\(z=1_V\in\operatorname{Fiber}_S(V,0\star1_V)\).

Source: derived here. -/
def identityTarget : row.endpointFiber ((0 : V ⟶ V) ≫ rowMap.τ₃) :=
  ⟨𝟙 V, by simp [row, rowMap]⟩

/-- No middle map followed by scalar two is the identity over Mod4.

\(\nexists f:V\to V,\ f\star2\,1_V=1_V\).

Source: derived here. -/
theorem twice_no_identity_preimage : ¬ ∃ f : V ⟶ V, f ≫ twice = 𝟙 V := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun k : V ⟶ V => k.hom (1 : R)) hf
  change (2 : R) * f.hom (1 : R) = 1 at h
  generalize f.hom (1 : R) = a at h
  fin_cases a <;> norm_num at h

/-- The identity target has a nonzero lifting obstruction.

\(o_b(1_V)\ne0\).

Source: derived here. -/
theorem identity_obstruction_ne_zero :
    kernelFiberLiftObstruction rowMap V base identityTarget ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := (kernelFiberLiftObstruction_eq_zero_iff rowMap V base identityTarget).mp h
  exact twice_no_identity_preimage ⟨x.val, congrArg Subtype.val hx⟩

/-- The identity middle map is a source point in the zero-endpoint fiber.

\(x=1_V\in\operatorname{Fiber}_S(V,0)\).

Source: derived here. -/
def identitySource : row.endpointFiber (0 : V ⟶ V) := ⟨𝟙 V, by simp [row]⟩

/-- Every row-map image has zero lifting obstruction, including scalar two.

\(o_b(\phi_*(1_V))=0\).

Source: derived here. -/
theorem twice_obstruction_zero :
    kernelFiberLiftObstruction rowMap V base (endpointFiberRowMap rowMap identitySource) = 0 := by
  apply (kernelFiberLiftObstruction_eq_zero_iff rowMap V base _).mpr
  exact ⟨identitySource, rfl⟩

end KernelFiberModFourObstruction
