/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Fibers of the last Hom map of a split short complex

Let `S` be a short complex in a preadditive category, `P` an object, and
`y : P ⟶ S.X₃`. The endpoint fiber consists of middle maps `x : P ⟶ S.X₂`
with `x ≫ S.g = y`. A splitting supplies a section representative and a
translation by each map `P ⟶ S.X₁`. The difference of two lifts is its first
coordinate, independent of the chosen splitting.

In formulas below, `⋆` is diagrammatic composition, matching Lean `≫`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S : ShortComplex C} {P : C}

/-- Middle maps with a fixed last endpoint.

\(\operatorname{Fiber}_S(P,y)=\{x:P\to S_2\mid x\star g=y\}\).

Source: defined here. -/
def endpointFiber (y : P ⟶ S.X₃) := {x : P ⟶ S.X₂ // x ≫ S.g = y}

/-- Two fiber points agree when their middle maps agree.

\(x=y\Longleftrightarrow x_{\rm mid}=y_{\rm mid}\).

Source: derived here. -/
@[ext] theorem endpointFiber_ext {y : P ⟶ S.X₃}
    {x z : S.endpointFiber y} (h : x.val = z.val) : x = z := Subtype.ext h

namespace Splitting

variable (s : S.Splitting) {y : P ⟶ S.X₃}

/-- The section gives a point in each endpoint fiber.

\(\operatorname{base}_s(y)=y\star\sigma\).

Source: defined here. -/
def fiberBase (y : P ⟶ S.X₃) : S.endpointFiber y :=
  ⟨y ≫ s.s, by rw [Category.assoc, s.s_g, Category.comp_id]⟩

/-- A first-endpoint map translates a middle lift without changing its endpoint.

\(T_a(x)=a\star f+x\).

Source: defined here. -/
def fiberTranslate (a : P ⟶ S.X₁) (x : S.endpointFiber y) : S.endpointFiber y :=
  ⟨a ≫ S.f + x.val, by
    rw [Preadditive.add_comp, Category.assoc, S.zero, comp_zero, zero_add, x.property]⟩

/-- The translated point has the displayed middle map.

\((T_a(x))_{\rm mid}=a\star f+x_{\rm mid}\).

Source: derived here. -/
theorem fiberTranslate_val (a : P ⟶ S.X₁) (x : S.endpointFiber y) :
    (fiberTranslate a x).val = a ≫ S.f + x.val := rfl

/-- Translation by zero fixes every lift.

\(T_0(x)=x\).

Source: derived here. -/
theorem fiberTranslate_zero (x : S.endpointFiber y) : fiberTranslate 0 x = x := by
  apply endpointFiber_ext
  change (0 : P ⟶ S.X₁) ≫ S.f + x.val = x.val
  rw [zero_comp, zero_add]

/-- Successive translations add their first-endpoint maps.

\(T_a(T_b(x))=T_{a+b}(x)\).

Source: derived here. -/
theorem fiberTranslate_add (a b : P ⟶ S.X₁) (x : S.endpointFiber y) :
    fiberTranslate a (fiberTranslate b x) = fiberTranslate (a + b) x := by
  apply endpointFiber_ext
  change a ≫ S.f + (b ≫ S.f + x.val) = (a + b) ≫ S.f + x.val
  rw [Preadditive.add_comp, add_assoc]

/-- The opposite translation is inverse to translation.

\(T_{-a}(T_a(x))=x\).

Source: derived here. -/
theorem fiberTranslate_neg (a : P ⟶ S.X₁) (x : S.endpointFiber y) :
    fiberTranslate (-a) (fiberTranslate a x) = x := by
  rw [fiberTranslate_add, neg_add_cancel, fiberTranslate_zero]

/-- The difference of two lifts is their middle difference followed by the retraction.

\(d_s(x,z)=(x_{\rm mid}-z_{\rm mid})\star r\).

Source: defined here. -/
def fiberDifference (x z : S.endpointFiber y) : P ⟶ S.X₁ := (x.val - z.val) ≫ s.r

/-- The first sequence map sends the difference coordinate to the middle difference.

\(d_s(x,z)\star f=x_{\rm mid}-z_{\rm mid}\).

Source: derived here. -/
theorem fiberDifference_comp_f (x z : S.endpointFiber y) :
    s.fiberDifference x z ≫ S.f = x.val - z.val := by
  have hz : (x.val - z.val) ≫ S.g = 0 := by
    rw [Preadditive.sub_comp, x.property, z.property, sub_self]
  change ((x.val - z.val) ≫ s.r) ≫ S.f = x.val - z.val
  rw [Category.assoc, s.r_f, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hz, zero_comp, sub_zero]

/-- A lift is obtained from another lift by its unique difference translation.

\(T_{d_s(x,z)}(z)=x\).

Source: derived here. -/
theorem fiberTranslate_difference (x z : S.endpointFiber y) :
    fiberTranslate (s.fiberDifference x z) z = x := by
  apply endpointFiber_ext
  change s.fiberDifference x z ≫ S.f + z.val = x.val
  rw [fiberDifference_comp_f, sub_add_cancel]

/-- The difference from a translated point is the translating first-endpoint map.

\(d_s(T_a(x),x)=a\).

Source: derived here. -/
theorem fiberDifference_translate (a : P ⟶ S.X₁) (x : S.endpointFiber y) :
    s.fiberDifference (fiberTranslate a x) x = a := by
  change ((a ≫ S.f + x.val) - x.val) ≫ s.r = a
  rw [add_sub_cancel_right, Category.assoc, s.f_r, Category.comp_id]

/-- A difference coordinate vanishes exactly when its two fiber points coincide.

\(d_s(x,z)=0\Longleftrightarrow x=z\).

Source: derived here. -/
theorem fiberDifference_eq_zero_iff (x z : S.endpointFiber y) :
    s.fiberDifference x z = 0 ↔ x = z := by
  constructor
  · intro h
    have hx := fiberTranslate_difference s x z
    rw [h, fiberTranslate_zero] at hx
    exact hx.symm
  · rintro rfl
    change (x.val - x.val) ≫ s.r = 0
    rw [sub_self, zero_comp]

/-- The difference coordinate is independent of the chosen splitting.

\(d_s(x,z)=d_t(x,z)\).

Source: derived here. -/
theorem fiberDifference_independent (t : S.Splitting) (x z : S.endpointFiber y) :
    s.fiberDifference x z = t.fiberDifference x z := by
  have h : s.fiberDifference x z ≫ S.f = t.fiberDifference x z ≫ S.f := by
    rw [fiberDifference_comp_f, fiberDifference_comp_f]
  have hh := congrArg (fun q : P ⟶ S.X₂ => q ≫ s.r) h
  simpa only [Category.assoc, s.f_r, Category.comp_id] using hh

/-- The section representative has zero first coordinate.

\((\operatorname{base}_s(y))_{\rm mid}\star r=0\).

Source: derived here. -/
theorem fiberBase_comp_r (y : P ⟶ S.X₃) : (s.fiberBase y).val ≫ s.r = 0 := by
  change (y ≫ s.s) ≫ s.r = 0
  rw [Category.assoc, s.s_r, comp_zero]

/-- The first coordinate identifies each endpoint fiber with the first-endpoint Hom group.

\(\operatorname{Fiber}_S(P,y)\simeq\operatorname{Hom}(P,S_1)\),
with forward map \(x\mapsto x_{\rm mid}\star r\) and inverse
\(a\mapsto a\star f+y\star\sigma\).

Source: defined here. -/
def fiberEquiv (y : P ⟶ S.X₃) : S.endpointFiber y ≃ (P ⟶ S.X₁) where
  toFun x := s.fiberDifference x (s.fiberBase y)
  invFun a := fiberTranslate a (s.fiberBase y)
  left_inv x := s.fiberTranslate_difference x (s.fiberBase y)
  right_inv a := s.fiberDifference_translate a (s.fiberBase y)

/-- The coordinate map of a fiber point is its retraction component.

\(e_{s,y}(x)=x_{\rm mid}\star r\).

Source: derived here. -/
theorem fiberEquiv_apply (x : S.endpointFiber y) : s.fiberEquiv y x = x.val ≫ s.r := by
  change (x.val - (s.fiberBase y).val) ≫ s.r = x.val ≫ s.r
  rw [Preadditive.sub_comp, fiberBase_comp_r, sub_zero]

/-- The inverse fiber coordinate is the sum of the inclusion and section representatives.

\((e_{s,y}^{-1}(a))_{\rm mid}=a\star f+y\star\sigma\).

Source: derived here. -/
theorem fiberEquiv_symm_val (a : P ⟶ S.X₁) :
    ((s.fiberEquiv y).symm a).val = a ≫ S.f + y ≫ s.s := rfl

end Splitting

end CategoryTheory.ShortComplex
