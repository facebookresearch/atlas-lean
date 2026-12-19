/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CompatibleSequenceFunctorSubmodules
public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilyKernelContainment

/-!
# Actual operator families earn compatible submodule data over original sequence functors

For original L:C→ShortComplex(ModuleCat R), choose actual families a,b,c on
its three objects with fixed arbitrary operator-index types. Original row
intertwining equations and actual source-map intertwining equations preserve
every simultaneous kernel. They earn exactly the structural compatible data
needed for native restricted and quotient functors. No ShortExact, quotient
isomorphism, naturality result or connecting-map outcome is stored as a field.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

open MathlibExt.RelationKernelLattice

universe uC vC uR v uJ uK uH

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  (L : C ⥤ ShortComplex (ModuleCat.{v} R))
  {J : Type uJ} {K : Type uK} {H : Type uH}

/-- **Original operator families and actual intertwining equations over the sequence functor.**
Specify aⱼ(X),bₖ(X),cₕ(X), selectors r:K→J,s:H→K, actual original
row squares f a_{r(k)}=b_k f,g b_{s(h)}=c_h g and source-map squares
L(u)ᵢ aᵢ(X)=aᵢ(Y)L(u)ᵢ. These are original coefficient maps/equalities,
not the compatible kernel containment, exactness or connecting-map conclusions.

Source: derived here.
-/
structure SequenceOperatorFamilies where
  a : ∀ X : C, J → Module.End R (L.obj X).X₁
  b : ∀ X : C, K → Module.End R (L.obj X).X₂
  c : ∀ X : C, H → Module.End R (L.obj X).X₃
  r : K → J
  s : H → K
  row_f : ∀ X k, (L.obj X).f.hom.comp (a X (r k)) = (b X k).comp (L.obj X).f.hom
  row_g : ∀ X h, (L.obj X).g.hom.comp (b X (s h)) = (c X h).comp (L.obj X).g.hom
  map_a : ∀ {X Y : C} (u : X ⟶ Y) j,
    (L.map u).τ₁.hom.comp (a X j) = (a Y j).comp (L.map u).τ₁.hom
  map_b : ∀ {X Y : C} (u : X ⟶ Y) k,
    (L.map u).τ₂.hom.comp (b X k) = (b Y k).comp (L.map u).τ₂.hom
  map_c : ∀ {X Y : C} (u : X ⟶ Y) h,
    (L.map u).τ₃.hom.comp (c X h) = (c Y h).comp (L.map u).τ₃.hom

namespace SequenceOperatorFamilies

variable {L} (A : SequenceOperatorFamilies L (J := J) (K := K) (H := H))

/-- **Actual family intertwiners earn compatible original simultaneous-kernel submodules.**
For the original A data, set K₁(X)=⋂ⱼker(aⱼ(X)),K₂(X)=⋂ₖker(bₖ(X)),
K₃(X)=⋂ₕker(cₕ(X)). Original row/source squares give their necessary native
containments via familyIntertwiner_kernel_containment. Arbitrary/empty operator
indices are retained; no kernel row or quotient model outcome is supplied.

Source: derived here.
-/
def compatibleKernels : CompatibleSequenceSubmodules L where
  K₁ X := ⨅ j, (A.a X j).ker
  K₂ X := ⨅ k, (A.b X k).ker
  K₃ X := ⨅ h, (A.c X h).ker
  row_f X := familyIntertwiner_kernel_containment (A.a X) (A.b X) A.r
    (L.obj X).f.hom (A.row_f X)
  row_g X := familyIntertwiner_kernel_containment (A.b X) (A.c X) A.s
    (L.obj X).g.hom (A.row_g X)
  map₁ u := familyIntertwiner_kernel_containment (A.a _) (A.a _) id
    (L.map u).τ₁.hom (A.map_a u)
  map₂ u := familyIntertwiner_kernel_containment (A.b _) (A.b _) id
    (L.map u).τ₂.hom (A.map_b u)
  map₃ u := familyIntertwiner_kernel_containment (A.c _) (A.c _) id
    (L.map u).τ₃.hom (A.map_c u)

end SequenceOperatorFamilies

end CategoryTheory.ShortComplex
