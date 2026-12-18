/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.CountableTriangularPrefix
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Native finite-prefix quotients of countable products

Zero extension is a section of the actual finite-prefix projection.
The native coimage comparison therefore identifies the cokernel of its
kernel with the specified finite product. The computed triangular map
induces the same finite-prefix comparison on these native quotients.

A functor transports the original split projection without needing to
preserve the countable product. Its mapped quotient comparison retains
the original quotient projection. No upper support bound is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Limits.Pi

variable {C : Type uC} [Category.{vC} C]

section Projection

variable [Preadditive C]

/-- Restrict the original countable product to its specified finite prefix. -/
def finitePrefixProjection (N : ℕ) (X : ℕ → C) [HasProduct X]
    [HasProduct (fun k : Fin N => X k.val)] :
    (∏ᶜ X) ⟶ ∏ᶜ (fun k : Fin N => X k.val) :=
  Pi.map' (fun k : Fin N => k.val) (fun _ => 𝟙 _)

/-- The original zero extension is a section of the finite-prefix projection. -/
@[reassoc (attr := simp)]
theorem finitePrefixSection_projection (N : ℕ) (X : ℕ → C) [HasProduct X]
    [HasProduct (fun k : Fin N => X k.val)] :
    finitePrefixSection N X ≫ finitePrefixProjection N X = 𝟙 _ :=
  finitePrefixSection_comp N X

instance finitePrefixProjection_epi (N : ℕ) (X : ℕ → C) [HasProduct X]
    [HasProduct (fun k : Fin N => X k.val)] : Epi (finitePrefixProjection N X) :=
  epi_of_epi_fac (finitePrefixSection_projection N X)

end Projection

variable [Abelian C]

/-- The quotient by the native prefix kernel is the original finite product. -/
def finitePrefixQuotientIso (N : ℕ) (X : ℕ → C) [HasProduct X]
    [HasProduct (fun k : Fin N => X k.val)] :
    cokernel (kernel.ι (finitePrefixProjection N X)) ≅ ∏ᶜ (fun k : Fin N => X k.val) :=
  asIso (Abelian.factorThruCoimage (finitePrefixProjection N X))

/-- The native quotient comparison retains the literal original prefix projection. -/
@[reassoc (attr := simp)]
theorem finitePrefixQuotientIso_π_hom (N : ℕ) (X : ℕ → C) [HasProduct X]
    [HasProduct (fun k : Fin N => X k.val)] :
    cokernel.π (kernel.ι (finitePrefixProjection N X)) ≫ (finitePrefixQuotientIso N X).hom =
      finitePrefixProjection N X :=
  Abelian.coimage.fac (finitePrefixProjection N X)

section Triangular

variable (X Y : ℕ → C) [HasProduct X] [HasProduct Y]
  (d : ∀ n, X n ≅ Y n) (a : ∀ n, (k : Fin n) → X k.val ⟶ Y n)
  (N : ℕ) [HasProduct (fun k : Fin N => X k.val)]
  [HasProduct (fun k : Fin N => Y k.val)]

local notation "T" => lowerTriangularIso X Y d a
local notation "FT" => lowerTriangularFinitePrefixIso X Y d a N
local notation "px" => finitePrefixProjection N X
local notation "py" => finitePrefixProjection N Y
local notation "qx" => finitePrefixQuotientIso N X
local notation "qy" => finitePrefixQuotientIso N Y

/-- The computed triangular product map induces the native coimage map
between the actual prefix quotients. -/
def lowerTriangularPrefixQuotientMap : cokernel (kernel.ι px) ⟶ cokernel (kernel.ι py) :=
  (Abelian.coim (C := C)).map
    (Arrow.homMk T.hom FT.hom (lowerTriangularFinitePrefixIso_hom_comm X Y d a N).symm)

/-- The induced quotient map retains the original countable triangular map. -/
@[reassoc (attr := simp)]
theorem lowerTriangularPrefixQuotientMap_π :
    cokernel.π (kernel.ι px) ≫ lowerTriangularPrefixQuotientMap X Y d a N =
      T.hom ≫ cokernel.π (kernel.ι py) :=
  cokernel.π_desc _ _ _

/-- The native quotient map is the same computed finite-prefix block
under the original quotient identifications. -/
@[reassoc]
theorem lowerTriangularPrefixQuotientMap_comm :
    lowerTriangularPrefixQuotientMap X Y d a N ≫ qy.hom = qx.hom ≫ FT.hom := by
  apply (cancel_epi (cokernel.π (kernel.ι px))).1
  simp only [Category.assoc]
  rw [← Category.assoc, lowerTriangularPrefixQuotientMap_π,
    Category.assoc, finitePrefixQuotientIso_π_hom,
    finitePrefixQuotientIso_π_hom_assoc]
  exact (lowerTriangularFinitePrefixIso_hom_comm X Y d a N).symm

/-- The computed finite block gives the actual isomorphism of native
prefix quotients, without assuming a global inverse. -/
def lowerTriangularPrefixQuotientIso : cokernel (kernel.ι px) ≅ cokernel (kernel.ι py) :=
  qx ≪≫ FT ≪≫ qy.symm

/-- The computed quotient isomorphism has exactly the original coimage map. -/
@[simp]
theorem lowerTriangularPrefixQuotientIso_hom :
    (lowerTriangularPrefixQuotientIso X Y d a N).hom =
      lowerTriangularPrefixQuotientMap X Y d a N := by
  apply (cancel_mono qy.hom).1
  simp only [lowerTriangularPrefixQuotientIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (lowerTriangularPrefixQuotientMap_comm X Y d a N).symm

end Triangular

section MappedProjection

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (N : ℕ) (X : ℕ → C) [HasProduct X]
  [HasProduct (fun k : Fin N => X k.val)] (H : C ⥤ D)

local notation "p" => finitePrefixProjection N X
local notation "q" => finitePrefixQuotientIso N X

local instance mappedFinitePrefixProjection_epi : Epi (H.map p) :=
  epi_of_epi_fac (show H.map (finitePrefixSection N X) ≫ H.map p = 𝟙 _ from by
    rw [← H.map_comp, finitePrefixSection_projection N X, H.map_id])

/-- The quotient of the mapped original split projection retains the
mapped finite product, without any product-preservation hypothesis. -/
def mappedFinitePrefixQuotientIso :
    cokernel (kernel.ι (H.map p)) ≅ H.obj (∏ᶜ (fun k : Fin N => X k.val)) :=
  asIso (Abelian.factorThruCoimage (H.map p))

/-- The mapped native quotient comparison is characterized by the
same image of the original finite-prefix projection. -/
@[reassoc (attr := simp)]
theorem mappedFinitePrefixQuotientIso_π_hom :
    cokernel.π (kernel.ι (H.map p)) ≫ (mappedFinitePrefixQuotientIso N X H).hom = H.map p :=
  Abelian.coimage.fac (H.map p)

/-- A functor carries the original native split-prefix quotient to the
native quotient of its mapped projection. -/
def finitePrefixQuotientMapIso :
    H.obj (cokernel (kernel.ι p)) ≅ cokernel (kernel.ι (H.map p)) :=
  H.mapIso q ≪≫ (mappedFinitePrefixQuotientIso N X H).symm

/-- This comparison preserves the original quotient projection;
it does not identify the image of a countable product with another product. -/
@[reassoc (attr := simp)]
theorem finitePrefixQuotientMapIso_π_hom :
    H.map (cokernel.π (kernel.ι p)) ≫ (finitePrefixQuotientMapIso N X H).hom =
      cokernel.π (kernel.ι (H.map p)) := by
  apply (cancel_mono (mappedFinitePrefixQuotientIso N X H).hom).1
  simp only [finitePrefixQuotientMapIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [mappedFinitePrefixQuotientIso_π_hom, ← H.map_comp, finitePrefixQuotientIso_π_hom]

end MappedProjection

end CategoryTheory.Limits.Pi
