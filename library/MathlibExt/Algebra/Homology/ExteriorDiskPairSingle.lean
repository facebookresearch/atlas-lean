/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairHomologyIso
public import Mathlib.Algebra.Homology.Single
public import Lean.Elab.Tactic.Omega

/-!
# The single-degree tensor complex of a disk pair

The mixed cycle and its readout define chain maps between the degree-two exterior disk pair
and the complex concentrated in degree one. Their composite on the single-degree
complex is the identity. The other composite is the mixed chain projector.

\(E(K)\mathrel{\mathop{\rightleftarrows}^{P_{11}}_{I_{11}}}T_{11}[1],
  \quad P_{11}I_{11}=1\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex
open scoped TensorProduct

variable (R : Type uR) [CommRing R] (M N : ModuleCat.{uM} R)

local notation "E" => exteriorDiskPair R M N
local notation "T" => diskPairMixedModule R M N

/-- The mixed tensor module is placed in degree one by the single-complex functor.

\(T[1]_i=T\) for \(i=1\), and \(T[1]_i=0\) otherwise.

Source: derived here. -/
abbrev exteriorDiskPairSingle : ChainComplex (ModuleCat.{max uR uM} R) ℕ :=
  (HomologicalComplex.single (ModuleCat.{max uR uM} R) (ComplexShape.down ℕ) 1).obj T

/-- The mixed readout gives a chain map into the single-degree tensor complex.

\(P:E(K)\to T[1]\).

Source: derived here. -/
def exteriorDiskPairToSingle : E ⟶ exteriorDiskPairSingle R M N :=
  HomologicalComplex.mkHomToSingle (exteriorDiskPairMixedReadout R M N) (by
    intro i hi
    change 1 + 1 = i at hi
    have : i = 2 := by omega
    subst i
    exact exteriorDiskPairMixedReadout_boundary R M N)

/-- The mixed cycle gives a chain map from the single-degree tensor complex.

\(I:T[1]\to E(K)\).

Source: derived here. -/
def exteriorDiskPairFromSingle : exteriorDiskPairSingle R M N ⟶ E :=
  HomologicalComplex.mkHomFromSingle (exteriorDiskPairMixedPoint R M N) (by
    intro i hi
    change i + 1 = 1 at hi
    have : i = 0 := by omega
    subst i
    exact exteriorDiskPairMixedPoint_cycle R M N)

/-- The degree-one component of the projection is the mixed readout followed by the
single-object identification.

\(P_1=p_{11}\,e^{-1}\).

Source: derived here. -/
theorem exteriorDiskPairToSingle_f_one :
    (exteriorDiskPairToSingle R M N).f 1 = exteriorDiskPairMixedReadout R M N ≫
      (singleObjXSelf (ComplexShape.down ℕ) 1 T).inv := by
  exact HomologicalComplex.mkHomToSingle_f _ _

/-- The degree-one component of the section is the single-object identification followed by the
mixed cycle.

\(I_1=e\,i_{11}\).

Source: derived here. -/
theorem exteriorDiskPairFromSingle_f_one :
    (exteriorDiskPairFromSingle R M N).f 1 =
      (singleObjXSelf (ComplexShape.down ℕ) 1 T).hom ≫ exteriorDiskPairMixedPoint R M N := by
  exact HomologicalComplex.mkHomFromSingle_f _ _

/-- The projection retracts the section as chain maps.

\(P\circ I=\mathrm{id}_{T[1]}\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairFromSingle_toSingle :
    exteriorDiskPairFromSingle R M N ≫ exteriorDiskPairToSingle R M N =
      𝟙 (exteriorDiskPairSingle R M N) := by
  apply HomologicalComplex.from_single_hom_ext
  let e := singleObjXSelf (ComplexShape.down ℕ) 1 T
  have h := congrArg (fun f : T ⟶ T => e.hom ≫ f ≫ e.inv)
    (exteriorDiskPairMixedReadout_point R M N)
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    exteriorDiskPairFromSingle_f_one, exteriorDiskPairToSingle_f_one, Category.assoc,
    Category.comp_id, Category.id_comp, Iso.hom_inv_id] using h

/-- The mixed chain projector is the section after the projection.

\(Q=I\circ P\).

Source: derived here. -/
def exteriorDiskPairChainProjector : E ⟶ E :=
  exteriorDiskPairToSingle R M N ≫ exteriorDiskPairFromSingle R M N

/-- In degree one the chain projector is the mixed tensor projector.

\(Q_1=i_{11}\circ p_{11}\).

Source: derived here. -/
theorem exteriorDiskPairChainProjector_f_one :
    (exteriorDiskPairChainProjector R M N).f 1 =
      exteriorDiskPairMixedReadout R M N ≫ exteriorDiskPairMixedPoint R M N := by
  simp only [exteriorDiskPairChainProjector, HomologicalComplex.comp_f,
    exteriorDiskPairToSingle_f_one, exteriorDiskPairFromSingle_f_one,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Away from degree one the chain projector vanishes.

\(Q_i=0\) for \(i\ne1\).

Source: derived here. -/
theorem exteriorDiskPairChainProjector_f_of_ne (i : ℕ) (hi : i ≠ 1) :
    (exteriorDiskPairChainProjector R M N).f i = 0 := by
  have hzero := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 1 T i hi
  have h : (exteriorDiskPairToSingle R M N).f i = 0 := hzero.eq_of_tgt _ _
  simp only [exteriorDiskPairChainProjector, HomologicalComplex.comp_f, h, zero_comp]

/-- The mixed chain projector is idempotent.

\(Q^2=Q\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairChainProjector_comp :
    exteriorDiskPairChainProjector R M N ≫ exteriorDiskPairChainProjector R M N =
      exteriorDiskPairChainProjector R M N := by
  calc
    _ = exteriorDiskPairToSingle R M N ≫
        (exteriorDiskPairFromSingle R M N ≫ exteriorDiskPairToSingle R M N) ≫
          exteriorDiskPairFromSingle R M N := by
            simp only [exteriorDiskPairChainProjector, Category.assoc]
    _ = _ := by simp only [exteriorDiskPairFromSingle_toSingle, Category.comp_id,
      exteriorDiskPairChainProjector]

end exteriorPower
