/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairCoefficientHomology

/-!
# Coefficient transformations and the mixed homology coordinate

An arbitrary natural transformation between additive coefficient functors induces a chain
map of the coefficient disk pairs. The cycle sections and homology readouts commute with
this map. No component of the transformation is required to be invertible.

\(H_1(\alpha_E)\circ I_F=I_G\circ\alpha_T,\qquad
  P_G\circ H_1(\alpha_E)=\alpha_T\circ P_F\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uD vD

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [Abelian D]
variable {F G : ModuleCat.{max uR uM} R ⥤ D} [F.Additive] [G.Additive]
variable (α : F ⟶ G)

local notation "E" => exteriorDiskPair R M N
local notation "T" => diskPairMixedModule R M N
local notation "CF" => exteriorDiskPairCoefficientComplex R M N F
local notation "CG" => exteriorDiskPairCoefficientComplex R M N G
local notation "aE" => (α.mapHomologicalComplex (ComplexShape.down ℕ)).app E

/-- The lifted coefficient mixed cycles commute with an arbitrary coefficient transformation.

\(Z_1(\alpha_E)\circ\widetilde I_F=\widetilde I_G\circ\alpha_T\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientCycle_naturality :
    exteriorDiskPairCoefficientCycle R M N F ≫ HomologicalComplex.cyclesMap aE 1 =
      α.app T ≫ exteriorDiskPairCoefficientCycle R M N G := by
  apply (cancel_mono (CG.iCycles 1)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i_assoc,
    exteriorDiskPairCoefficientCycle_i, exteriorDiskPairCoefficientCycle_i_assoc]
  change F.map (exteriorDiskPairMixedPoint R M N) ≫ α.app (E.X 1) =
    α.app T ≫ G.map (exteriorDiskPairMixedPoint R M N)
  exact α.naturality (exteriorDiskPairMixedPoint R M N)

/-- The coefficient homology sections commute with the induced chain map.

\(H_1(\alpha_E)\circ I_F=I_G\circ\alpha_T\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientHomologySection_naturality :
    exteriorDiskPairCoefficientHomologySection R M N F ≫
        HomologicalComplex.homologyMap aE 1 =
      α.app T ≫ exteriorDiskPairCoefficientHomologySection R M N G := by
  calc
    _ = (exteriorDiskPairCoefficientCycle R M N F ≫
        HomologicalComplex.cyclesMap aE 1) ≫ CG.homologyπ 1 := by
          simp only [exteriorDiskPairCoefficientHomologySection, Category.assoc,
            HomologicalComplex.homologyπ_naturality,
            HomologicalComplex.homologyπ_naturality_assoc]
    _ = _ := by
      rw [exteriorDiskPairCoefficientCycle_naturality]
      simp only [exteriorDiskPairCoefficientHomologySection, Category.assoc]

/-- The coefficient homology readouts commute with the induced chain map.

\(P_G\circ H_1(\alpha_E)=\alpha_T\circ P_F\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientHomologyReadout_naturality :
    HomologicalComplex.homologyMap aE 1 ≫ exteriorDiskPairCoefficientHomologyReadout R M N G =
      exteriorDiskPairCoefficientHomologyReadout R M N F ≫ α.app T := by
  apply (cancel_epi (exteriorDiskPairCoefficientHomologyIso R M N F).inv).1
  change exteriorDiskPairCoefficientHomologySection R M N F ≫
      (HomologicalComplex.homologyMap aE 1 ≫
        exteriorDiskPairCoefficientHomologyReadout R M N G) =
    exteriorDiskPairCoefficientHomologySection R M N F ≫
      (exteriorDiskPairCoefficientHomologyReadout R M N F ≫ α.app T)
  calc
    _ = (α.app T ≫ exteriorDiskPairCoefficientHomologySection R M N G) ≫
        exteriorDiskPairCoefficientHomologyReadout R M N G := by
          rw [← Category.assoc, exteriorDiskPairCoefficientHomologySection_naturality]
    _ = α.app T := by
      simp only [Category.assoc, exteriorDiskPairCoefficientHomologySection_readout,
        Category.comp_id]
    _ = _ := by
      simp only [← Category.assoc, exteriorDiskPairCoefficientHomologySection_readout,
        Category.id_comp]

/-- The computed coefficient homology isomorphism is natural in coefficient transformations.

\(\Phi_G\circ H_1(\alpha_E)=\alpha_T\circ\Phi_F\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientHomologyIso_naturality :
    HomologicalComplex.homologyMap aE 1 ≫ (exteriorDiskPairCoefficientHomologyIso R M N G).hom =
      (exteriorDiskPairCoefficientHomologyIso R M N F).hom ≫ α.app T :=
  exteriorDiskPairCoefficientHomologyReadout_naturality R M N α

/-- The induced coefficient homology maps respect composition of natural transformations.

\(H_1((\beta\circ\alpha)_E)=H_1(\beta_E)\circ H_1(\alpha_E)\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientTransformation_homology_comp
    {H : ModuleCat.{max uR uM} R ⥤ D} [H.Additive] (β : G ⟶ H) :
    HomologicalComplex.homologyMap
        (((α ≫ β).mapHomologicalComplex (ComplexShape.down ℕ)).app E) 1 =
      HomologicalComplex.homologyMap aE 1 ≫
        HomologicalComplex.homologyMap
          ((β.mapHomologicalComplex (ComplexShape.down ℕ)).app E) 1 := by
  rw [NatTrans.mapHomologicalComplex_comp]
  change HomologicalComplex.homologyMap
    (aE ≫ (β.mapHomologicalComplex (ComplexShape.down ℕ)).app E) 1 = _
  exact HomologicalComplex.homologyMap_comp _ _ _

end exteriorPower
