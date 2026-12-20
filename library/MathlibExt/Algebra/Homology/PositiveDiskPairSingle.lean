/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.PositiveExteriorDiskPairInterior
public import Mathlib.Algebra.Homology.Single
public import Lean.Elab.Tactic.Omega

/-!
# The single-degree interior complex of a disk pair

The interior point and its readout define chain maps between the positive-degree exterior
disk pair and the complex concentrated in degree one on its interior module. Their composite
on the single complex is the identity. The other composite is the interior chain projector.

\(E_d(K)\mathrel{\mathop{\rightleftarrows}^{P_d}_{I_d}}G_d[1],
  \quad P_d I_d=1\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R] (d : ℕ) [NeZero d] (M N : ModuleCat.{uM} R)

local notation "E" => positiveExteriorDiskPair R d M N
local notation "T" => positiveDiskPairInteriorModule R d M N

/-- The interior module is placed in degree one by the single-complex functor.

\(T[1]_i=T\) for \(i=1\), and \(T[1]_i=0\) otherwise.

Source: derived here. -/
abbrev positiveDiskPairSingle : ChainComplex (ModuleCat.{max uR uM} R) ℕ :=
  (HomologicalComplex.single (ModuleCat.{max uR uM} R) (ComplexShape.down ℕ) 1).obj T

/-- The mixed readout gives a chain map into the single-degree tensor complex.

\(P:E(K)\to T[1]\).

Source: derived here. -/
def positiveDiskPairToSingle : E ⟶ positiveDiskPairSingle R d M N :=
  HomologicalComplex.mkHomToSingle (positiveDiskPairInteriorReadout R d M N) (by
    intro i hi
    change 1 + 1 = i at hi
    have : i = 2 := by omega
    subst i
    exact positiveDiskPairInteriorReadout_boundary R d M N)

/-- The mixed cycle gives a chain map from the single-degree tensor complex.

\(I:T[1]\to E(K)\).

Source: derived here. -/
def positiveDiskPairFromSingle : positiveDiskPairSingle R d M N ⟶ E :=
  HomologicalComplex.mkHomFromSingle (positiveDiskPairInteriorPoint R d M N) (by
    intro i hi
    change i + 1 = 1 at hi
    have : i = 0 := by omega
    subst i
    exact positiveDiskPairInteriorPoint_cycle R d M N)

/-- The degree-one component of the projection is the mixed readout followed by the
single-object identification.

\(P_1=P_d\,e^{-1}\).

Source: derived here. -/
theorem positiveDiskPairToSingle_f_one :
    (positiveDiskPairToSingle R d M N).f 1 = positiveDiskPairInteriorReadout R d M N ≫
      (singleObjXSelf (ComplexShape.down ℕ) 1 T).inv := by
  exact HomologicalComplex.mkHomToSingle_f _ _

/-- The degree-one component of the section is the single-object identification followed by the
mixed cycle.

\(I_1=e\,I_d\).

Source: derived here. -/
theorem positiveDiskPairFromSingle_f_one :
    (positiveDiskPairFromSingle R d M N).f 1 =
      (singleObjXSelf (ComplexShape.down ℕ) 1 T).hom ≫ positiveDiskPairInteriorPoint R d M N := by
  exact HomologicalComplex.mkHomFromSingle_f _ _

/-- The projection retracts the section as chain maps.

\(P\circ I=\mathrm{id}_{T[1]}\).

Source: derived here. -/
@[reassoc]
theorem positiveDiskPairFromSingle_toSingle :
    positiveDiskPairFromSingle R d M N ≫ positiveDiskPairToSingle R d M N =
      𝟙 (positiveDiskPairSingle R d M N) := by
  apply HomologicalComplex.from_single_hom_ext
  let e := singleObjXSelf (ComplexShape.down ℕ) 1 T
  have h := congrArg (fun f : T ⟶ T => e.hom ≫ f ≫ e.inv)
    (positiveDiskPairInteriorReadout_point R d M N)
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    positiveDiskPairFromSingle_f_one, positiveDiskPairToSingle_f_one, Category.assoc,
    Category.comp_id, Category.id_comp, Iso.hom_inv_id] using h

/-- The mixed chain projector is the section after the projection.

\(Q=I\circ P\).

Source: derived here. -/
def positiveDiskPairChainProjector : E ⟶ E :=
  positiveDiskPairToSingle R d M N ≫ positiveDiskPairFromSingle R d M N

/-- In degree one the chain projector is the interior projector.

\(Q_1=I_d\circ P_d\).

Source: derived here. -/
theorem positiveDiskPairChainProjector_f_one :
    (positiveDiskPairChainProjector R d M N).f 1 =
      positiveDiskPairInteriorReadout R d M N ≫ positiveDiskPairInteriorPoint R d M N := by
  simp only [positiveDiskPairChainProjector, HomologicalComplex.comp_f,
    positiveDiskPairToSingle_f_one, positiveDiskPairFromSingle_f_one,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Away from degree one the chain projector vanishes.

\(Q_i=0\) for \(i\ne1\).

Source: derived here. -/
theorem positiveDiskPairChainProjector_f_of_ne (i : ℕ) (hi : i ≠ 1) :
    (positiveDiskPairChainProjector R d M N).f i = 0 := by
  have hzero := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 T i hi
  have h : (positiveDiskPairToSingle R d M N).f i = 0 := hzero.eq_of_tgt _ _
  simp only [positiveDiskPairChainProjector, HomologicalComplex.comp_f, h, zero_comp]

/-- The mixed chain projector is idempotent.

\(Q^2=Q\).

Source: derived here. -/
@[reassoc]
theorem positiveDiskPairChainProjector_comp :
    positiveDiskPairChainProjector R d M N ≫ positiveDiskPairChainProjector R d M N =
      positiveDiskPairChainProjector R d M N := by
  calc
    _ = positiveDiskPairToSingle R d M N ≫
        (positiveDiskPairFromSingle R d M N ≫ positiveDiskPairToSingle R d M N) ≫
          positiveDiskPairFromSingle R d M N := by
            simp only [positiveDiskPairChainProjector, Category.assoc]
    _ = _ := by simp only [positiveDiskPairFromSingle_toSingle, Category.comp_id,
      positiveDiskPairChainProjector]

end exteriorPower
