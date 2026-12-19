/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiber

/-!
# Base points and change of splitting in endpoint fibers

Each endpoint fiber is translated freely and transitively by the
first-endpoint Hom group. Choosing any lift as a base gives coordinates
by its difference from that lift. Replacing the base adds the difference
between the bases. For two splittings, the coordinate change is the
endpoint precomposed with the difference of the two sections.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S : ShortComplex C} (s : S.Splitting) {P : C} {y : P ⟶ S.X₃}

/-- Every lift can serve as a coordinate origin for its endpoint fiber.

\(e_b(x)=d_s(x,b),\quad e_b^{-1}(a)=T_a(b)\).

Source: derived here. -/
def fiberEquivOfBase (b : S.endpointFiber y) : S.endpointFiber y ≃ (P ⟶ S.X₁) where
  toFun x := s.fiberDifference x b
  invFun a := fiberTranslate a b
  left_inv x := s.fiberTranslate_difference x b
  right_inv a := s.fiberDifference_translate a b

/-- Differences satisfy the three-point cocycle identity.

\(d_s(x,z)=d_s(x,b)+d_s(b,z)\).

Source: derived here. -/
theorem fiberDifference_cocycle (x b z : S.endpointFiber y) :
    s.fiberDifference x z = s.fiberDifference x b + s.fiberDifference b z := by
  change (x.val - z.val) ≫ s.r = (x.val - b.val) ≫ s.r + (b.val - z.val) ≫ s.r
  rw [← Preadditive.add_comp]
  congr 1
  abel

/-- Reversing two points negates their difference.

\(d_s(x,z)=-d_s(z,x)\).

Source: derived here. -/
theorem fiberDifference_symm (x z : S.endpointFiber y) :
    s.fiberDifference x z = -s.fiberDifference z x := by
  change (x.val - z.val) ≫ s.r = -((z.val - x.val) ≫ s.r)
  have h : x.val - z.val = -(z.val - x.val) := by abel
  rw [h, Preadditive.neg_comp]

/-- Changing the coordinate origin adds the difference of the origins.

\(e_z(x)=e_b(x)+d_s(b,z)\).

Source: derived here. -/
theorem fiberEquivOfBase_change (x b z : S.endpointFiber y) :
    s.fiberEquivOfBase z x = s.fiberEquivOfBase b x + s.fiberDifference b z :=
  s.fiberDifference_cocycle x b z

/-- The section-based chart is the base chart at the chosen section lift.

\(e_{s,y}=e_{\operatorname{base}_s(y)}\).

Source: derived here. -/
theorem fiberEquiv_eq_base : s.fiberEquiv y = s.fiberEquivOfBase (s.fiberBase y) := rfl

/-- Two section representatives differ by their section difference precomposed with the endpoint.

\(d_s(\operatorname{base}_t(y),\operatorname{base}_s(y))
=y\star((\sigma_t-\sigma_s)\star r_s)\).

Source: derived here. -/
theorem fiberBase_difference (t : S.Splitting) :
    s.fiberDifference (t.fiberBase y) (s.fiberBase y) =
      y ≫ ((t.s - s.s) ≫ s.r) := by
  change (y ≫ t.s - y ≫ s.s) ≫ s.r = y ≫ ((t.s - s.s) ≫ s.r)
  rw [← Preadditive.comp_sub, Category.assoc]

/-- Changing splitting charts is an affine change of first coordinates.

\(e_{s,y}(x)=e_{t,y}(x)+y\star((\sigma_t-\sigma_s)\star r_s)\).

Source: derived here. -/
theorem fiberEquiv_change_splitting (t : S.Splitting) (x : S.endpointFiber y) :
    s.fiberEquiv y x = t.fiberEquiv y x + y ≫ ((t.s - s.s) ≫ s.r) := by
  change s.fiberDifference x (s.fiberBase y) =
    t.fiberDifference x (t.fiberBase y) + y ≫ ((t.s - s.s) ≫ s.r)
  rw [s.fiberDifference_cocycle x (t.fiberBase y) (s.fiberBase y),
    s.fiberDifference_independent t x (t.fiberBase y), s.fiberBase_difference t]

end CategoryTheory.ShortComplex.Splitting
