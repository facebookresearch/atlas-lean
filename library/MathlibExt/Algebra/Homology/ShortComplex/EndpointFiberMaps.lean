/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.EndpointFiber

/-!
# Source and row maps on endpoint fibers

For a short complex `S`, the fiber over `y : P ⟶ S.X₃` contains middle
maps with last endpoint `y`. Precomposition by `u : Q ⟶ P` maps this
fiber to the fiber over `u ≫ y`. A short-complex morphism `φ : S ⟶ T`
maps it to the fiber over `y ≫ φ.τ₃` by its middle component. Both maps
retain translations and differences; no compatibility of splittings
is assumed for their construction.

The notation `⋆` in formulas is diagrammatic composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T U : ShortComplex C} {P Q R : C}

/-- Source precomposition changes the endpoint by the same source map.

\(u^*(x)=u\star x_{\rm mid}\in\operatorname{Fiber}_S(Q,u\star y)\).

Source: derived here. -/
def endpointFiberPrecompose (u : Q ⟶ P) {y : P ⟶ S.X₃}
    (x : S.endpointFiber y) : S.endpointFiber (u ≫ y) :=
  ⟨u ≫ x.val, by rw [Category.assoc, x.property]⟩

/-- A row morphism transports the lift and endpoint by its middle and last components.

\(\phi_*(x)=x_{\rm mid}\star\phi_2\in\operatorname{Fiber}_T(P,y\star\phi_3)\).

Source: derived here. -/
def endpointFiberRowMap (φ : S ⟶ T) {y : P ⟶ S.X₃}
    (x : S.endpointFiber y) : T.endpointFiber (y ≫ φ.τ₃) :=
  ⟨x.val ≫ φ.τ₂, by rw [Category.assoc, φ.comm₂₃, ← Category.assoc, x.property]⟩

/-- Equality of endpoints identifies their fibers without changing middle maps.

\(y=z\Longrightarrow\operatorname{Fiber}_S(P,y)\to\operatorname{Fiber}_S(P,z)\).

Source: derived here. -/
def endpointFiberCast {y z : P ⟶ S.X₃} (h : y = z)
    (x : S.endpointFiber y) : S.endpointFiber z := ⟨x.val, x.property.trans h⟩

/-- Casting a fiber point preserves its middle map.

\((\operatorname{cast}_h(x))_{\rm mid}=x_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberCast_val {y z : P ⟶ S.X₃} (h : y = z) (x : S.endpointFiber y) :
    (endpointFiberCast h x).val = x.val := rfl

/-- Source and row transport commute on middle lifts.

\((u^*(\phi_*(x)))_{\rm mid}=(\phi_*(u^*(x)))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiber_source_row_val (u : Q ⟶ P) (φ : S ⟶ T)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    (endpointFiberPrecompose u (endpointFiberRowMap φ x)).val =
      (endpointFiberRowMap φ (endpointFiberPrecompose u x)).val :=
  (Category.assoc _ _ _).symm

/-- Source precomposition composes contravariantly.

\((b^*(a^*(x)))_{\rm mid}=((b\star a)^*(x))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberPrecompose_comp_val (a : Q ⟶ P) (b : R ⟶ Q)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    (endpointFiberPrecompose b (endpointFiberPrecompose a x)).val =
      (endpointFiberPrecompose (b ≫ a) x).val :=
  (Category.assoc _ _ _).symm

/-- Row transport composes in the order of the row morphisms.

\((\psi_*(\phi_*(x)))_{\rm mid}=((\phi\star\psi)_*(x))_{\rm mid}\).

Source: derived here. -/
theorem endpointFiberRowMap_comp_val (φ : S ⟶ T) (ψ : T ⟶ U)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    (endpointFiberRowMap ψ (endpointFiberRowMap φ x)).val =
      (endpointFiberRowMap (φ ≫ ψ) x).val := by
  change (x.val ≫ φ.τ₂) ≫ ψ.τ₂ = x.val ≫ (φ.τ₂ ≫ ψ.τ₂)
  exact Category.assoc _ _ _

namespace Splitting

variable (s : S.Splitting) (t : T.Splitting)

/-- Source transport takes a section representative to the corresponding new-source one.

\(u^*(\operatorname{base}_s(y))=\operatorname{base}_s(u\star y)\).

Source: derived here. -/
theorem fiberBase_source (u : Q ⟶ P) (y : P ⟶ S.X₃) :
    endpointFiberPrecompose u (s.fiberBase y) = s.fiberBase (u ≫ y) := by
  apply endpointFiber_ext
  exact (Category.assoc _ _ _).symm

/-- Source transport commutes with first-endpoint translation.

\(u^*(T_a(x))=T_{u\star a}(u^*(x))\).

Source: derived here. -/
theorem fiberTranslate_source (u : Q ⟶ P) (a : P ⟶ S.X₁)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    endpointFiberPrecompose u (fiberTranslate a x) =
      fiberTranslate (u ≫ a) (endpointFiberPrecompose u x) := by
  apply endpointFiber_ext
  change u ≫ (a ≫ S.f + x.val) = (u ≫ a) ≫ S.f + u ≫ x.val
  rw [Preadditive.comp_add, Category.assoc]

/-- Source transport precomposes the difference coordinate.

\(d_s(u^*(x),u^*(z))=u\star d_s(x,z)\).

Source: derived here. -/
theorem fiberDifference_source (u : Q ⟶ P) {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    s.fiberDifference (endpointFiberPrecompose u x) (endpointFiberPrecompose u z) =
      u ≫ s.fiberDifference x z := by
  change (u ≫ x.val - u ≫ z.val) ≫ s.r = u ≫ ((x.val - z.val) ≫ s.r)
  rw [← Preadditive.comp_sub, Category.assoc]

/-- Row transport sends first-endpoint translations through the first row component.

\(\phi_*(T_a(x))=T_{a\star\phi_1}(\phi_*(x))\).

Source: derived here. -/
theorem fiberTranslate_row (φ : S ⟶ T) (a : P ⟶ S.X₁)
    {y : P ⟶ S.X₃} (x : S.endpointFiber y) :
    endpointFiberRowMap φ (fiberTranslate a x) =
      fiberTranslate (a ≫ φ.τ₁) (endpointFiberRowMap φ x) := by
  apply endpointFiber_ext
  change (a ≫ S.f + x.val) ≫ φ.τ₂ = (a ≫ φ.τ₁) ≫ T.f + x.val ≫ φ.τ₂
  rw [Preadditive.add_comp]
  have h := congrArg (fun q : S.X₁ ⟶ T.X₂ => a ≫ q) φ.comm₁₂
  exact congrArg (fun q : P ⟶ T.X₂ => q + x.val ≫ φ.τ₂)
    (by simpa only [Category.assoc] using h.symm)

/-- Row transport sends the difference through the first row component without a splitting square.

\(d_t(\phi_*(x),\phi_*(z))=d_s(x,z)\star\phi_1\).

Source: derived here. -/
theorem fiberDifference_row (φ : S ⟶ T) {y : P ⟶ S.X₃}
    (x z : S.endpointFiber y) :
    t.fiberDifference (endpointFiberRowMap φ x) (endpointFiberRowMap φ z) =
      s.fiberDifference x z ≫ φ.τ₁ := by
  have h : (t.fiberDifference (endpointFiberRowMap φ x) (endpointFiberRowMap φ z)) ≫ T.f =
      (s.fiberDifference x z ≫ φ.τ₁) ≫ T.f := by
    have hright : (s.fiberDifference x z ≫ φ.τ₁) ≫ T.f =
        (x.val - z.val) ≫ φ.τ₂ := by
      rw [Category.assoc, φ.comm₁₂, ← Category.assoc, fiberDifference_comp_f]
    rw [fiberDifference_comp_f, hright]
    change x.val ≫ φ.τ₂ - z.val ≫ φ.τ₂ = (x.val - z.val) ≫ φ.τ₂
    exact (Preadditive.sub_comp _ _ _).symm
  have hh := congrArg (fun q : P ⟶ T.X₂ => q ≫ t.r) h
  simpa only [Category.assoc, t.f_r, Category.comp_id] using hh

end Splitting

end CategoryTheory.ShortComplex
