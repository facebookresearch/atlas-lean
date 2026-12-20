/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairAdditiveDeformation
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Homology after arbitrary additive coefficients

The mapped mixed cycle lifts to cycles and its mapped readout descends through opcycles.
The mixed retract identity gives one inverse equation. The transported deformation gives
the other equation on homology. Thus the first homology is the coefficient image of the
mixed tensor object for every additive functor to an abelian category.

\(H_1(F(E(K)))\cong F(M\otimes_R N)\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uD vD

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [Abelian D]
variable (F : ModuleCat.{max uR uM} R ⥤ D) [F.Additive]

local notation "C" => exteriorDiskPairCoefficientComplex R M N F
local notation "T" => diskPairMixedModule R M N

/-- The coefficient image of the mixed point is a cycle.

\(d_{C,1}\circ F(i_{11})=0\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientMixedPoint_cycle :
    F.map (exteriorDiskPairMixedPoint R M N) ≫ C.d 1 0 = 0 := by
  change F.map (exteriorDiskPairMixedPoint R M N) ≫
    F.map ((exteriorDiskPair R M N).d 1 0) = 0
  rw [← Functor.map_comp, exteriorDiskPairMixedPoint_cycle, Functor.map_zero]

/-- The coefficient image of the mixed readout annihilates boundaries.

\(F(p_{11})\circ d_{C,2}=0\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientMixedReadout_boundary :
    C.d 2 1 ≫ F.map (exteriorDiskPairMixedReadout R M N) = 0 := by
  change F.map ((exteriorDiskPair R M N).d 2 1) ≫
    F.map (exteriorDiskPairMixedReadout R M N) = 0
  rw [← Functor.map_comp, exteriorDiskPairMixedReadout_boundary, Functor.map_zero]

/-- The coefficient mixed point lifts to the cycle object.

\(\widetilde I_F:F(T)\to Z_1(C)\).

Source: derived here. -/
def exteriorDiskPairCoefficientCycle : F.obj T ⟶ C.cycles 1 :=
  C.liftCycles (F.map (exteriorDiskPairMixedPoint R M N)) 0 rfl
    (exteriorDiskPairCoefficientMixedPoint_cycle R M N F)

/-- The coefficient mixed readout descends through the opcycle object.

\(\widetilde P_F:O_1(C)\to F(T)\).

Source: derived here. -/
def exteriorDiskPairCoefficientOpcycle : C.opcycles 1 ⟶ F.obj T :=
  C.descOpcycles (F.map (exteriorDiskPairMixedReadout R M N)) 2 rfl
    (exteriorDiskPairCoefficientMixedReadout_boundary R M N F)

/-- The cycle lift has the prescribed coefficient point as its inclusion.

\(\iota_Z\circ\widetilde I_F=F(i_{11})\).

Source: derived here. -/
@[reassoc (attr := simp)]
theorem exteriorDiskPairCoefficientCycle_i :
    exteriorDiskPairCoefficientCycle R M N F ≫ C.iCycles 1 =
      F.map (exteriorDiskPairMixedPoint R M N) :=
  C.liftCycles_i _ 0 rfl _

/-- The opcycle descent has the prescribed coefficient readout as its projection.

\(\widetilde P_F\circ\pi_O=F(p_{11})\).

Source: derived here. -/
@[reassoc (attr := simp)]
theorem exteriorDiskPair_p_CoefficientOpcycle :
    C.pOpcycles 1 ≫ exteriorDiskPairCoefficientOpcycle R M N F =
      F.map (exteriorDiskPairMixedReadout R M N) :=
  C.p_descOpcycles _ 2 rfl _

/-- The coefficient mixed cycle defines a morphism into homology.

\(I_F:F(T)\to H_1(C)\).

Source: derived here. -/
def exteriorDiskPairCoefficientHomologySection : F.obj T ⟶ C.homology 1 :=
  exteriorDiskPairCoefficientCycle R M N F ≫ C.homologyπ 1

/-- The coefficient mixed readout defines a morphism from homology.

\(P_F:H_1(C)\to F(T)\).

Source: derived here. -/
def exteriorDiskPairCoefficientHomologyReadout : C.homology 1 ⟶ F.obj T :=
  C.homologyι 1 ≫ exteriorDiskPairCoefficientOpcycle R M N F

/-- The coefficient homology readout retracts the coefficient mixed section.

\(P_F\circ I_F=1_{F(T)}\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientHomologySection_readout :
    exteriorDiskPairCoefficientHomologySection R M N F ≫
        exteriorDiskPairCoefficientHomologyReadout R M N F = 𝟙 (F.obj T) := by
  calc
    _ = exteriorDiskPairCoefficientCycle R M N F ≫
        (C.homologyπ 1 ≫ C.homologyι 1) ≫ exteriorDiskPairCoefficientOpcycle R M N F := by
          simp only [exteriorDiskPairCoefficientHomologySection,
            exteriorDiskPairCoefficientHomologyReadout, Category.assoc]
    _ = exteriorDiskPairCoefficientCycle R M N F ≫
        (C.iCycles 1 ≫ C.pOpcycles 1) ≫ exteriorDiskPairCoefficientOpcycle R M N F :=
          congrArg (fun f => exteriorDiskPairCoefficientCycle R M N F ≫ f ≫
            exteriorDiskPairCoefficientOpcycle R M N F) (C.homology_π_ι 1)
    _ = F.map (exteriorDiskPairMixedPoint R M N) ≫
        F.map (exteriorDiskPairMixedReadout R M N) := by
          simp only [Category.assoc, exteriorDiskPairCoefficientCycle_i_assoc,
            exteriorDiskPair_p_CoefficientOpcycle]
    _ = _ := by rw [← Functor.map_comp, exteriorDiskPairMixedReadout_point, Functor.map_id]

/-- The homology map of the coefficient projector is its readout followed by its section.

\(H_1(Q_F)=I_F\circ P_F\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientProjector_homology :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientProjector R M N F) 1 =
      exteriorDiskPairCoefficientHomologyReadout R M N F ≫
        exteriorDiskPairCoefficientHomologySection R M N F := by
  apply (cancel_epi (C.homologyπ 1)).1
  apply (cancel_mono (C.homologyι 1)).1
  have hleft :
      (C.homologyπ 1 ≫
          HomologicalComplex.homologyMap (exteriorDiskPairCoefficientProjector R M N F) 1) ≫
        C.homologyι 1 = C.iCycles 1 ≫ F.map (exteriorDiskPairMixedReadout R M N) ≫
          F.map (exteriorDiskPairMixedPoint R M N) ≫ C.pOpcycles 1 := by
    simp only [HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.homologyπ_naturality_assoc, Category.assoc,
      HomologicalComplex.homology_π_ι, HomologicalComplex.homology_π_ι_assoc,
      HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
      exteriorDiskPairCoefficientProjector_f_one]
  have hright :
      (C.homologyπ 1 ≫ (exteriorDiskPairCoefficientHomologyReadout R M N F ≫
          exteriorDiskPairCoefficientHomologySection R M N F)) ≫ C.homologyι 1 =
        C.iCycles 1 ≫ F.map (exteriorDiskPairMixedReadout R M N) ≫
          F.map (exteriorDiskPairMixedPoint R M N) ≫ C.pOpcycles 1 := by
    simp only [exteriorDiskPairCoefficientHomologyReadout,
      exteriorDiskPairCoefficientHomologySection, Category.assoc,
      HomologicalComplex.homology_π_ι, HomologicalComplex.homology_π_ι_assoc,
      exteriorDiskPair_p_CoefficientOpcycle, exteriorDiskPair_p_CoefficientOpcycle_assoc,
      exteriorDiskPairCoefficientCycle_i, exteriorDiskPairCoefficientCycle_i_assoc]
  exact hleft.trans hright.symm

/-- The coefficient mixed section is also a right inverse of the homology readout.

\(I_F\circ P_F=1_{H_1(C)}\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientHomologyReadout_section :
    exteriorDiskPairCoefficientHomologyReadout R M N F ≫
        exteriorDiskPairCoefficientHomologySection R M N F = 𝟙 (C.homology 1) := by
  have h := (exteriorDiskPairCoefficientDeformation R M N F).homologyMap_eq 1
  rw [HomologicalComplex.homologyMap_id, exteriorDiskPairCoefficientProjector_homology] at h
  exact h.symm

/-- The coefficient mixed maps identify first homology with the coefficient tensor
object.

\(H_1(F(E(K)))\cong F(T_{11})\).

Source: derived here. -/
def exteriorDiskPairCoefficientHomologyIso : C.homology 1 ≅ F.obj T where
  hom := exteriorDiskPairCoefficientHomologyReadout R M N F
  inv := exteriorDiskPairCoefficientHomologySection R M N F
  hom_inv_id := exteriorDiskPairCoefficientHomologyReadout_section R M N F
  inv_hom_id := exteriorDiskPairCoefficientHomologySection_readout R M N F

end exteriorPower
