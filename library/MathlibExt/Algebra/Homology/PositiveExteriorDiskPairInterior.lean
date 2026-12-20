/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.PositiveExteriorDiskPair
public import MathlibExt.LinearAlgebra.ExteriorPower.ProductInteriorDecomposition

/-!
# Interior cycles of a positive-degree exterior disk pair

The interior product weights are cycles in degree one. Their readout annihilates boundaries
and retracts their injection. The two extreme projectors and the interior projector give
the degree-one decomposition needed for a deformation onto the interior module.

\(G_n=\bigoplus_{i+j=n,\ i,j>0}\Lambda^iM\otimes_R\Lambda^jN\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (n : ℕ) [NeZero n]
variable (M N : ModuleCat.{uM} R)

local notation "E" => positiveExteriorDiskPair R n M N

/-- The interior module is the sum of the two-positive-weight exterior tensor factors.

\(G_n=\bigoplus_{i+j=n,\ i,j>0}\Lambda^iM\otimes_R\Lambda^jN\).

Source: derived here. -/
abbrev positiveDiskPairInteriorModule : ModuleCat.{max uR uM} R :=
  ModuleCat.of R (ProductInterior.Pieces R M N n)

/-- The interior product injection is a degree-one morphism into the exterior disk pair.

\(I_n:G_n\to E_n(K)_1\).

Source: derived here. -/
def positiveDiskPairInteriorPoint : positiveDiskPairInteriorModule R n M N ⟶ E.X 1 :=
  ModuleCat.ofHom (ProductInterior.exteriorInjection R M N n)

/-- The interior product readout is a degree-one morphism from the exterior disk pair.

\(P_n:E_n(K)_1\to G_n\).

Source: derived here. -/
def positiveDiskPairInteriorReadout : E.X 1 ⟶ positiveDiskPairInteriorModule R n M N :=
  ModuleCat.ofHom (ProductInterior.exteriorReadout R M N n)

/-- The interior point is a cycle for the outgoing exterior differential.

\(d_1\circ I_n=0\).

Source: derived here. -/
theorem positiveDiskPairInteriorPoint_cycle :
    positiveDiskPairInteriorPoint R n M N ≫ E.d 1 0 = 0 := by
  ext x
  exact congrArg (fun f => f x) (ProductInterior.exteriorInjection_fst R M N n)

/-- The interior readout annihilates the incoming exterior differential.

\(P_n\circ d_2=0\).

Source: derived here. -/
theorem positiveDiskPairInteriorReadout_boundary :
    E.d 2 1 ≫ positiveDiskPairInteriorReadout R n M N = 0 := by
  ext x
  exact congrArg (fun f => f x) (ProductInterior.exteriorReadout_inr R M N n)

/-- The interior readout retracts the interior point before passing to homology.

\(P_n\circ I_n=1_{G_n}\).

Source: derived here. -/
@[reassoc]
theorem positiveDiskPairInteriorReadout_point :
    positiveDiskPairInteriorPoint R n M N ≫ positiveDiskPairInteriorReadout R n M N =
      𝟙 (positiveDiskPairInteriorModule R n M N) := by
  ext x
  exact congrArg (fun f => f x) (ProductInterior.exteriorReadout_injection R M N n)

/-- The first exterior inclusion supplies the outgoing differential section.

\(h_0=\Lambda^n(\mathrm{inl})\).

Source: derived here. -/
def positiveDiskPairOutgoingSection : E.X 0 ⟶ E.X 1 :=
  ModuleCat.ofHom (_root_.exteriorPower.map n (LinearMap.inl R M N))

/-- The second exterior projection supplies the incoming boundary retraction.

\(h_1=\Lambda^n(\mathrm{snd})\).

Source: derived here. -/
def positiveDiskPairBoundaryRetraction : E.X 1 ⟶ E.X 2 :=
  ModuleCat.ofHom (_root_.exteriorPower.map n (LinearMap.snd R M N))

/-- The outgoing differential retracts its section.

\(d_1\circ h_0=1_{E_0}\).

Source: derived here. -/
@[reassoc]
theorem positiveDiskPairOutgoingSection_d :
    positiveDiskPairOutgoingSection R n M N ≫ E.d 1 0 = 𝟙 (E.X 0) := by
  ext x
  change _root_.exteriorPower.map n (LinearMap.fst R M N)
    (_root_.exteriorPower.map n (LinearMap.inl R M N) x) = x
  rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
  have h : (LinearMap.fst R M N).comp (LinearMap.inl R M N) = LinearMap.id := by ext m; rfl
  rw [h, _root_.exteriorPower.map_id, LinearMap.id_apply]

/-- The incoming boundary map is retracted by the second exterior projection.

\(h_1\circ d_2=1_{E_2}\).

Source: derived here. -/
@[reassoc]
theorem positiveDiskPair_d_boundaryRetraction :
    E.d 2 1 ≫ positiveDiskPairBoundaryRetraction R n M N = 𝟙 (E.X 2) := by
  ext x
  change _root_.exteriorPower.map n (LinearMap.snd R M N)
    (_root_.exteriorPower.map n (LinearMap.inr R M N) x) = x
  rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
  have h : (LinearMap.snd R M N).comp (LinearMap.inr R M N) = LinearMap.id := by ext y; rfl
  rw [h, _root_.exteriorPower.map_id, LinearMap.id_apply]

/-- The two extreme chain terms and the interior projector sum to the middle identity.

\(h_0d_1+d_2h_1+I_nP_n=1_{E_1}\).

Source: derived here. -/
theorem positiveDiskPair_middle_decomposition :
    E.d 1 0 ≫ positiveDiskPairOutgoingSection R n M N +
      positiveDiskPairBoundaryRetraction R n M N ≫ E.d 2 1 +
      positiveDiskPairInteriorReadout R n M N ≫ positiveDiskPairInteriorPoint R n M N =
        𝟙 (E.X 1) := by
  ext x
  exact congrArg (fun f => f x) (ProductInterior.endpoint_interior_decomposition R n M N)

end exteriorPower
