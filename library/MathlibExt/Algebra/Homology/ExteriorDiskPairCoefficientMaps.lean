/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairCoefficientTransformations
public import MathlibExt.Algebra.Homology.ExteriorDiskPairNaturality

/-!
# Endpoint maps after additive coefficients

Maps of the two disk-pair endpoints induce maps of the coefficient complexes. The computed
first-homology coordinate identifies these maps with the coefficient images of the tensor
maps. The same calculation commutes with arbitrary coefficient transformations.

\(\Phi_{F,M',N'}H_1(F(E(a,b)))=F(a\otimes b)\Phi_{F,M,N}\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uD vD

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R]
variable {M N M' N' : ModuleCat.{uM} R} (a : M ⟶ M') (b : N ⟶ N')
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [Abelian D]
variable (F : ModuleCat.{max uR uM} R ⥤ D) [F.Additive]

local notation "C" => exteriorDiskPairCoefficientComplex R M N F
local notation "C'" => exteriorDiskPairCoefficientComplex R M' N' F

/-- Endpoint maps induce the corresponding chain map after additive coefficients.

\(E_F(a,b)=F(E(a,b))\).

Source: derived here. -/
def exteriorDiskPairCoefficientMap : C ⟶ C' :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (exteriorDiskPairMap R a b)

/-- The coefficient mixed cycle lifts commute with endpoint maps.

\(Z_1(E_F(a,b))\circ\widetilde I_{F,M,N}=\widetilde I_{F,M',N'}\circ F(a\otimes b)\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientCycle_map :
    exteriorDiskPairCoefficientCycle R M N F ≫
        HomologicalComplex.cyclesMap (exteriorDiskPairCoefficientMap R a b F) 1 =
      F.map (diskPairMixedModuleMap R a b) ≫ exteriorDiskPairCoefficientCycle R M' N' F := by
  apply (cancel_mono (C'.iCycles 1)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.cyclesMap_i_assoc, exteriorDiskPairCoefficientCycle_i,
    exteriorDiskPairCoefficientCycle_i_assoc]
  change F.map (exteriorDiskPairMixedPoint R M N) ≫
      F.map ((exteriorDiskPairMap R a b).f 1) =
    F.map (diskPairMixedModuleMap R a b) ≫ F.map (exteriorDiskPairMixedPoint R M' N')
  have h := congrArg F.map (exteriorDiskPairMixedPoint_naturality R a b)
  simpa only [Functor.map_comp] using h

/-- The coefficient homology sections commute with endpoint maps.

\(H_1(E_F(a,b))\circ I_{F,M,N}=I_{F,M',N'}\circ F(a\otimes b)\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientHomologySection_map :
    exteriorDiskPairCoefficientHomologySection R M N F ≫
        HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 =
      F.map (diskPairMixedModuleMap R a b) ≫
        exteriorDiskPairCoefficientHomologySection R M' N' F := by
  calc
    _ = (exteriorDiskPairCoefficientCycle R M N F ≫
        HomologicalComplex.cyclesMap (exteriorDiskPairCoefficientMap R a b F) 1) ≫
          C'.homologyπ 1 := by
            simp only [exteriorDiskPairCoefficientHomologySection, Category.assoc,
              HomologicalComplex.homologyπ_naturality,
              HomologicalComplex.homologyπ_naturality_assoc]
    _ = _ := by
      rw [exteriorDiskPairCoefficientCycle_map]
      simp only [exteriorDiskPairCoefficientHomologySection, Category.assoc]

/-- The coefficient homology readouts commute with endpoint maps.

\(P_{F,M',N'}\circ H_1(E_F(a,b))=F(a\otimes b)\circ P_{F,M,N}\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientHomologyReadout_map :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 ≫
        exteriorDiskPairCoefficientHomologyReadout R M' N' F =
      exteriorDiskPairCoefficientHomologyReadout R M N F ≫
        F.map (diskPairMixedModuleMap R a b) := by
  apply (cancel_epi (exteriorDiskPairCoefficientHomologyIso R M N F).inv).1
  change exteriorDiskPairCoefficientHomologySection R M N F ≫
      (HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 ≫
        exteriorDiskPairCoefficientHomologyReadout R M' N' F) =
    exteriorDiskPairCoefficientHomologySection R M N F ≫
      (exteriorDiskPairCoefficientHomologyReadout R M N F ≫
        F.map (diskPairMixedModuleMap R a b))
  calc
    _ = (F.map (diskPairMixedModuleMap R a b) ≫
        exteriorDiskPairCoefficientHomologySection R M' N' F) ≫
          exteriorDiskPairCoefficientHomologyReadout R M' N' F := by
            rw [← Category.assoc, exteriorDiskPairCoefficientHomologySection_map]
    _ = F.map (diskPairMixedModuleMap R a b) := by
      simp only [Category.assoc, exteriorDiskPairCoefficientHomologySection_readout,
        Category.comp_id]
    _ = _ := by
      simp only [← Category.assoc, exteriorDiskPairCoefficientHomologySection_readout,
        Category.id_comp]

/-- The homology map is the tensor map conjugated by the computed coefficient isomorphisms.

\(H_1(E_F(a,b))=\Phi_F'^{-1}\circ F(a\otimes b)\circ\Phi_F\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientHomologyMap_eq :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 =
      (exteriorDiskPairCoefficientHomologyIso R M N F).hom ≫
        F.map (diskPairMixedModuleMap R a b) ≫
          (exteriorDiskPairCoefficientHomologyIso R M' N' F).inv := by
  calc
    _ = (HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 ≫
        (exteriorDiskPairCoefficientHomologyIso R M' N' F).hom) ≫
          (exteriorDiskPairCoefficientHomologyIso R M' N' F).inv := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by rw [exteriorDiskPairCoefficientHomologyReadout_map]

/-- Endpoint transport and coefficient transport commute as homology maps.

\(H_1(\alpha_{E'})\circ H_1(E_F(a,b))=H_1(E_G(a,b))\circ H_1(\alpha_E)\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientMap_transformation
    {G : ModuleCat.{max uR uM} R ⥤ D} [G.Additive] (α : F ⟶ G) :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b F) 1 ≫
        HomologicalComplex.homologyMap
          ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app (exteriorDiskPair R M' N')) 1 =
      HomologicalComplex.homologyMap
          ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app (exteriorDiskPair R M N)) 1 ≫
        HomologicalComplex.homologyMap (exteriorDiskPairCoefficientMap R a b G) 1 := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  exact NatTrans.mapHomologicalComplex_naturality α (exteriorDiskPairMap R a b)

end exteriorPower
