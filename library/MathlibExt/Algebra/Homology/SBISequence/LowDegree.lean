/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module


public import MathlibExt.Algebra.Homology.SBISequence
public import MathlibExt.Algebra.Homology.ShortComplex.Exact

/-!
# Cyclic homology at the connective boundary

In a connective exact SBI diagram, the maps out of ordinary homology
identify cyclic homology in degrees zero and one. The degree-zero
identification is the inclusion itself. In degree one the same
inclusion exhibits the cokernel of the first connecting map.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.NatSBIDiagram

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {D D' : NatSBIDiagram (A := A)}

/-- The degree-zero inclusion identifies ordinary and cyclic homology. -/
def homologyZeroIso (D : NatSBIDiagram (A := A)) (hD : D.ConnectiveBoundary) :
    D.H 0 ≅ D.HC 0 :=
  @asIso _ _ _ _ (D.I 0) hD.isIso_I_zero

/-- The forward map of the degree-zero identification is the inclusion. -/
@[simp]
theorem homologyZeroIso_hom (D : NatSBIDiagram (A := A)) (hD : D.ConnectiveBoundary) :
    (D.homologyZeroIso hD).hom = D.I 0 :=
  rfl

/-- The degree-zero identification commutes with maps of SBI diagrams. -/
@[reassoc]
theorem Hom.homologyZeroIso_naturality (F : D ⟶ D')
    (hD : D.ConnectiveBoundary) (hD' : D'.ConnectiveBoundary) :
    (D.homologyZeroIso hD).hom ≫ F.hcMap 0 =
      F.hMap 0 ≫ (D'.homologyZeroIso hD').hom :=
  F.I_naturality 0

/-- Cyclic homology in degree one is the cokernel of the first connecting map. -/
def cokernelBZeroIsoHCOne (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (cD : D.ConnectiveBoundary) :
    cokernel (D.B 0) ≅ D.HC 1 := by
  let R := ShortComplex.mk (D.B 0) (D.I 1) (D.B_comp_I 0)
  have hR : R.Exact := hD.exact_BI 0
  letI : Epi R.g := cD.epi_I_one
  exact ShortComplex.cokernelDescIsoOfExactOfEpi hR

/-- The cokernel identification is induced by the degree-one inclusion. -/
@[reassoc (attr := simp)]
theorem cokernelBZeroIsoHCOne_π_hom (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (cD : D.ConnectiveBoundary) :
    cokernel.π (D.B 0) ≫ (D.cokernelBZeroIsoHCOne hD cD).hom = D.I 1 := by
  change cokernel.π (D.B 0) ≫
    cokernel.desc (D.B 0) (D.I 1) (D.B_comp_I 0) = D.I 1
  exact cokernel.π_desc _ _ _

/-- The inverse cokernel identification recovers the quotient from ordinary homology. -/
@[reassoc (attr := simp)]
theorem I_one_comp_cokernelBZeroIsoHCOne_inv (D : NatSBIDiagram (A := A))
    (hD : D.Exact) (cD : D.ConnectiveBoundary) :
    D.I 1 ≫ (D.cokernelBZeroIsoHCOne hD cD).inv = cokernel.π (D.B 0) := by
  let e := D.cokernelBZeroIsoHCOne hD cD
  calc
    D.I 1 ≫ e.inv = (cokernel.π (D.B 0) ≫ e.hom) ≫ e.inv :=
      (congrArg (fun f : D.H 1 ⟶ D.HC 1 => f ≫ e.inv)
        (D.cokernelBZeroIsoHCOne_π_hom hD cD)).symm
    _ = cokernel.π (D.B 0) := by rw [Category.assoc, e.hom_inv_id, Category.comp_id]

/-- A map of SBI diagrams induces a map on the first connecting-map cokernels. -/
def Hom.cokernelBZeroMap (F : D ⟶ D') : cokernel (D.B 0) ⟶ cokernel (D'.B 0) :=
  cokernel.map (D.B 0) (D'.B 0) (F.hcMap 0) (F.hMap 1) (F.B_naturality 0)

/-- The induced cokernel morphism lifts the ordinary degree-one map. -/
@[reassoc (attr := simp)]
theorem Hom.π_cokernelBZeroMap (F : D ⟶ D') :
    cokernel.π (D.B 0) ≫ F.cokernelBZeroMap =
      F.hMap 1 ≫ cokernel.π (D'.B 0) :=
  cokernel.π_desc _ _ _

/-- The identification of cyclic homology in degree one with the cokernel is natural. -/
@[reassoc]
theorem Hom.cokernelBZeroIsoHCOne_naturality (F : D ⟶ D')
    (hD : D.Exact) (hD' : D'.Exact)
    (cD : D.ConnectiveBoundary) (cD' : D'.ConnectiveBoundary) :
    (D.cokernelBZeroIsoHCOne hD cD).hom ≫ F.hcMap 1 =
      F.cokernelBZeroMap ≫ (D'.cokernelBZeroIsoHCOne hD' cD').hom := by
  apply (cancel_epi (cokernel.π (D.B 0))).1
  calc
    cokernel.π (D.B 0) ≫ (D.cokernelBZeroIsoHCOne hD cD).hom ≫ F.hcMap 1 =
        D.I 1 ≫ F.hcMap 1 := D.cokernelBZeroIsoHCOne_π_hom_assoc hD cD _
    _ = F.hMap 1 ≫ D'.I 1 := F.I_naturality 1
    _ = cokernel.π (D.B 0) ≫ F.cokernelBZeroMap ≫
        (D'.cokernelBZeroIsoHCOne hD' cD').hom := by
      simp only [F.π_cokernelBZeroMap_assoc, D'.cokernelBZeroIsoHCOne_π_hom]

/-- Two morphisms out of cyclic degree one agree if their ordinary readouts agree. -/
theorem hom_ext_HCOne (D : NatSBIDiagram (A := A)) (cD : D.ConnectiveBoundary)
    {Y : A} {f g : D.HC 1 ⟶ Y} (h : D.I 1 ≫ f = D.I 1 ≫ g) : f = g := by
  letI : Epi (D.I 1) := cD.epi_I_one
  exact (cancel_epi (D.I 1)).1 h

end CategoryTheory.NatSBIDiagram

end
