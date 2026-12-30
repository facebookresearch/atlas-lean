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


public import MathlibExt.Algebra.Homology.ConnesSBI.HomologyWindows
public import MathlibExt.Algebra.Homology.Hochschild.KaehlerExactQuotient
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Degree-one cyclic homology in differential coordinates

Suppose the degree-zero cyclic group and degree-one ordinary group of a
Connes presentation are identified with an algebra and its Kähler
differentials. If the first connecting map is the universal derivation
in those coordinates, the degree-one cyclic group is the quotient by
exact differentials. Its quotient map and its algebra-map naturality
are inherited from the degree-one inclusion of the SBI sequence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open ModuleCat.Algebra.Hochschild

namespace CategoryTheory.ConnesSBIPresentation

universe u v

variable {k : Type u} [CommRing k] {A B : Type v}
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The universal derivation as a morphism of ground-ring modules. -/
abbrev kaehlerDifferentialMorphism (k : Type u) (A : Type v)
    [CommRing k] [CommRing A] [Algebra k A] :
    ModuleCat.of k A ⟶ ModuleCat.of k (KaehlerDifferential k A) :=
  ModuleCat.ofHom (KaehlerDifferential.D k A).toLinearMap

/-- A degree-zero and degree-one coordinate chart for the first SBI connecting map. -/
structure KaehlerBoundaryChart
    (P : ConnesSBIPresentation (A := ModuleCat.{v} k)) (A : Type v)
    [CommRing A] [Algebra k A] where
  /-- The chart in degree-zero cyclic homology. -/
  cyclicZero : P.HC 0 ≅ ModuleCat.of k A
  /-- The chart in degree-one ordinary homology. -/
  ordinaryOne : P.ordinary.homology 1 ≅ ModuleCat.of k (KaehlerDifferential k A)
  /-- The first SBI connecting map is the universal derivation in these charts. -/
  boundary : P.B 0 ≫ ordinaryOne.hom = cyclicZero.hom ≫ kaehlerDifferentialMorphism k A

variable {P Q : ConnesSBIPresentation (A := ModuleCat.{v} k)}

/-- In a differential chart, the degree-one cyclic group is the quotient by exact differentials. -/
def KaehlerBoundaryChart.cyclicOneIso (T : KaehlerBoundaryChart P A) :
    P.HC 1 ≅ ModuleCat.of k (KaehlerExactQuotient k A) :=
  P.cokernelBZeroIsoHCOne.symm ≪≫
    (cokernel.mapIso (P.B 0) (kaehlerDifferentialMorphism k A)
      T.cyclicZero T.ordinaryOne T.boundary ≪≫
      ModuleCat.cokernelIsoRangeQuotient (kaehlerDifferentialMorphism k A))

/-- The comparison sends the degree-one inclusion to the ordinary differential quotient. -/
@[reassoc]
theorem KaehlerBoundaryChart.I_one_comp_cyclicOneIso_hom (T : KaehlerBoundaryChart P A) :
    P.I 1 ≫ T.cyclicOneIso.hom = T.ordinaryOne.hom ≫ ModuleCat.ofHom (kaehlerClass k A) := by
  let d := kaehlerDifferentialMorphism k A
  let e := cokernel.mapIso (P.B 0) d T.cyclicZero T.ordinaryOne T.boundary
  let q := ModuleCat.cokernelIsoRangeQuotient d
  have hI : P.I 1 ≫ P.cokernelBZeroIsoHCOne.inv = cokernel.π (P.B 0) :=
    P.sbiDiagram.I_one_comp_cokernelBZeroIsoHCOne_inv
      P.sbiDiagram_exact P.sbiDiagram_connectiveBoundary
  have hE : cokernel.π (P.B 0) ≫ e.hom = T.ordinaryOne.hom ≫ cokernel.π d :=
    cokernel.π_desc _ _ _
  have hQ : cokernel.π d ≫ q.hom = ModuleCat.ofHom (kaehlerClass k A) :=
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom d
  change P.I 1 ≫ P.cokernelBZeroIsoHCOne.inv ≫ e.hom ≫ q.hom =
    T.ordinaryOne.hom ≫ ModuleCat.ofHom (kaehlerClass k A)
  calc
    _ = (P.I 1 ≫ P.cokernelBZeroIsoHCOne.inv) ≫ e.hom ≫ q.hom :=
      (Category.assoc _ _ _).symm
    _ = cokernel.π (P.B 0) ≫ e.hom ≫ q.hom := by rw [hI]
    _ = (T.ordinaryOne.hom ≫ cokernel.π d) ≫ q.hom := by
      rw [← Category.assoc, hE]
    _ = T.ordinaryOne.hom ≫ ModuleCat.ofHom (kaehlerClass k A) := by
      rw [Category.assoc, hQ]

/-- The differential-coordinate comparison is natural for compatible algebra maps. -/
@[reassoc]
theorem KaehlerBoundaryChart.cyclicOneIso_naturality
    (T : KaehlerBoundaryChart P A) (U : KaehlerBoundaryChart Q B)
    (F : P ⟶ Q) (f : A →ₐ[k] B)
    (h : F.hMap 1 ≫ U.ordinaryOne.hom = T.ordinaryOne.hom ≫ ModuleCat.ofHom (kaehlerMap f)) :
    T.cyclicOneIso.hom ≫ ModuleCat.ofHom (kaehlerExactMap f) =
      F.hcMap 1 ≫ U.cyclicOneIso.hom := by
  letI : Epi (P.I 1) := P.epi_I_one
  have hClass : ModuleCat.ofHom (kaehlerClass k A) ≫ ModuleCat.ofHom (kaehlerExactMap f) =
      ModuleCat.ofHom (kaehlerMap f) ≫ ModuleCat.ofHom (kaehlerClass k B) := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (kaehlerExactMap_class f)
  apply (cancel_epi (P.I 1)).1
  calc
    _ = T.ordinaryOne.hom ≫ ModuleCat.ofHom (kaehlerClass k A) ≫
          ModuleCat.ofHom (kaehlerExactMap f) :=
      T.I_one_comp_cyclicOneIso_hom_assoc _
    _ = T.ordinaryOne.hom ≫ ModuleCat.ofHom (kaehlerMap f) ≫ ModuleCat.ofHom (kaehlerClass k B) :=
      congrArg (fun g : ModuleCat.of k (KaehlerDifferential k A) ⟶
        ModuleCat.of k (KaehlerExactQuotient k B) => T.ordinaryOne.hom ≫ g) hClass
    _ = F.hMap 1 ≫ U.ordinaryOne.hom ≫ ModuleCat.ofHom (kaehlerClass k B) := by
      rw [← Category.assoc, ← h, Category.assoc]
    _ = F.hMap 1 ≫ Q.I 1 ≫ U.cyclicOneIso.hom :=
      congrArg (fun g : Q.ordinary.homology 1 ⟶ ModuleCat.of k (KaehlerExactQuotient k B) =>
        F.hMap 1 ≫ g) U.I_one_comp_cyclicOneIso_hom.symm
    _ = _ := (F.toSBIHom.I_naturality_assoc 1 U.cyclicOneIso.hom).symm

end CategoryTheory.ConnesSBIPresentation

end
