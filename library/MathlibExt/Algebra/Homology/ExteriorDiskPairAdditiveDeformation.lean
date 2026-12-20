/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairDeformation

/-!
# Additive transport of the disk-pair deformation

An additive functor transports the section, projection and homotopy of the exterior disk
pair. It therefore preserves this deformation without a kernel, cokernel or exactness
preservation condition.

\(F(E(K))\simeq F(T_{11}[1])\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uD vD

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)
variable {D : Type uD} [Category.{vD} D] [Preadditive D]
variable (F : ModuleCat.{max uR uM} R ⥤ D) [F.Additive]

local notation "E" => exteriorDiskPair R M N
local notation "T" => diskPairMixedModule R M N

/-- The coefficient complex is obtained by applying the additive functor degreewise.

\(C_F=F(E(K))\).

Source: derived here. -/
abbrev exteriorDiskPairCoefficientComplex : ChainComplex D ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj E

/-- The mapped single complex retains the chosen tensor object in degree one.

\(S_F=F(T_{11}[1])\).

Source: derived here. -/
abbrev exteriorDiskPairCoefficientSingle : ChainComplex D ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (exteriorDiskPairSingle R M N)

/-- The chain projection is transported by the additive coefficient functor.

\(F(P):C_F\to S_F\).

Source: derived here. -/
def exteriorDiskPairCoefficientToSingle :
    exteriorDiskPairCoefficientComplex R M N F ⟶ exteriorDiskPairCoefficientSingle R M N F :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (exteriorDiskPairToSingle R M N)

/-- The chain section is transported by the additive coefficient functor.

\(F(I):S_F\to C_F\).

Source: derived here. -/
def exteriorDiskPairCoefficientFromSingle :
    exteriorDiskPairCoefficientSingle R M N F ⟶ exteriorDiskPairCoefficientComplex R M N F :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (exteriorDiskPairFromSingle R M N)

/-- The transported projection retracts the transported section.

\(F(P)\circ F(I)=1\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientFromSingle_toSingle :
    exteriorDiskPairCoefficientFromSingle R M N F ≫
        exteriorDiskPairCoefficientToSingle R M N F =
      𝟙 (exteriorDiskPairCoefficientSingle R M N F) := by
  unfold exteriorDiskPairCoefficientFromSingle exteriorDiskPairCoefficientToSingle
  rw [← Functor.map_comp, exteriorDiskPairFromSingle_toSingle, Functor.map_id]

/-- The transported projector is the coefficient image of the mixed projector.

\(Q_F=F(Q)\).

Source: derived here. -/
def exteriorDiskPairCoefficientProjector :
    exteriorDiskPairCoefficientComplex R M N F ⟶ exteriorDiskPairCoefficientComplex R M N F :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (exteriorDiskPairChainProjector R M N)

/-- The coefficient projector is the composite of the transported projection and section.

\(Q_F=F(I)\circ F(P)\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientProjector_eq :
    exteriorDiskPairCoefficientProjector R M N F =
      exteriorDiskPairCoefficientToSingle R M N F ≫
        exteriorDiskPairCoefficientFromSingle R M N F := by
  exact (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp _ _

/-- The coefficient projector remains idempotent.

\(Q_F^2=Q_F\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientProjector_comp :
    exteriorDiskPairCoefficientProjector R M N F ≫
        exteriorDiskPairCoefficientProjector R M N F =
      exteriorDiskPairCoefficientProjector R M N F := by
  unfold exteriorDiskPairCoefficientProjector
  rw [← Functor.map_comp, exteriorDiskPairChainProjector_comp]

/-- In degree one the coefficient projector factors through the coefficient tensor object.

\((Q_F)_1=F(i_{11})\circ F(p_{11})\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientProjector_f_one :
    (exteriorDiskPairCoefficientProjector R M N F).f 1 =
      F.map (exteriorDiskPairMixedReadout R M N) ≫ F.map (exteriorDiskPairMixedPoint R M N) := by
  change F.map ((exteriorDiskPairChainProjector R M N).f 1) = _
  rw [exteriorDiskPairChainProjector_f_one, Functor.map_comp]

/-- Away from degree one the coefficient projector is zero.

\((Q_F)_i=0\) for \(i\ne1\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientProjector_f_of_ne (i : ℕ) (hi : i ≠ 1) :
    (exteriorDiskPairCoefficientProjector R M N F).f i = 0 := by
  change F.map ((exteriorDiskPairChainProjector R M N).f i) = 0
  rw [exteriorDiskPairChainProjector_f_of_ne R M N i hi, Functor.map_zero]

/-- The coefficient identity is homotopic to the coefficient mixed projector.

\(\mathrm{id}_{C_F}\simeq Q_F\).

Source: derived here. -/
def exteriorDiskPairCoefficientDeformation :
    Homotopy (𝟙 (exteriorDiskPairCoefficientComplex R M N F))
      (exteriorDiskPairCoefficientProjector R M N F) :=
  (Homotopy.ofEq
    (((F.mapHomologicalComplex (ComplexShape.down ℕ)).map_id E).symm)).trans
      (F.mapHomotopy (exteriorDiskPairDeformation R M N))

/-- The entire chain-homotopy equivalence is preserved by additive coefficients.

\(C_F\simeq S_F\).

Source: derived here. -/
def exteriorDiskPairCoefficientDeformationEquiv :
    HomotopyEquiv (exteriorDiskPairCoefficientComplex R M N F)
      (exteriorDiskPairCoefficientSingle R M N F) :=
  F.mapHomotopyEquiv (exteriorDiskPairDeformationEquiv R M N)

end exteriorPower
