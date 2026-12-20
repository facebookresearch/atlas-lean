/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.PositiveDiskPairDeformation
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Full homology of a positive-degree exterior disk pair

The chain deformation identifies the positive-degree exterior disk pair with the native
single complex on its interior module. Its first homology is therefore the sum of the
two-positive-weight exterior tensor factors. Every other homology degree is zero.

\(H_1(E_d(K))\cong\bigoplus_{i+j=d,\ i,j>0}\Lambda^iM\otimes_R\Lambda^jN\), \(d>0\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R] (d : ℕ) [NeZero d] (M N : ModuleCat.{uM} R)

local notation "E" => positiveExteriorDiskPair R d M N
local notation "G" => positiveDiskPairInteriorModule R d M N

/-- The chain deformation computes the full first homology as the interior module.

\(\Phi_d:H_1(E_d(K))\cong G_d(M,N)\).

Source: derived here. -/
def positiveDiskPairHomologyIso : E.homology 1 ≅ G :=
  (positiveDiskPairDeformationEquiv R d M N).toHomologyIso 1 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 1 G

/-- The homology injection of an interior element is the inverse of the computed coordinate.

\(I_{H,d}:G_d\to H_1(E_d(K))\).

Source: derived here. -/
def positiveDiskPairHomologySection : G ⟶ E.homology 1 :=
  (positiveDiskPairHomologyIso R d M N).inv

/-- The coordinate of the homology class of an interior element is that element itself.

\(\Phi_d I_{H,d}=1_{G_d}\).

Source: derived here. -/
@[reassoc]
theorem positiveDiskPairHomologySection_coordinate :
    positiveDiskPairHomologySection R d M N ≫ (positiveDiskPairHomologyIso R d M N).hom =
      𝟙 G :=
  (positiveDiskPairHomologyIso R d M N).inv_hom_id

/-- A nonzero interior tensor gives a nonzero first-homology class.

\(z\ne0\Longrightarrow I_{H,d}(z)\ne0\).

Source: derived here. -/
theorem positiveDiskPairHomologySection_ne_zero (z : G) (hz : z ≠ 0) :
    positiveDiskPairHomologySection R d M N z ≠ 0 := by
  intro h
  have hc := congrArg (positiveDiskPairHomologyIso R d M N).hom h
  have hr := congrArg (fun f => f z) (positiveDiskPairHomologySection_coordinate R d M N)
  exact hz (hr.symm.trans (by simpa only [map_zero] using hc))

/-- All homology degrees other than one are zero objects.

\(H_i(E_d(K))=0\) for \(i\ne1\).

Source: derived here. -/
theorem positiveDiskPair_isZero_homology_of_ne (i : ℕ) (hi : i ≠ 1) :
    IsZero (E.homology i) :=
  IsZero.of_iso
    (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 1 G i hi)
    ((positiveDiskPairDeformationEquiv R d M N).toHomologyIso i)

/-- A detected nonzero interior class prevents contraction of the positive-degree exterior
disk pair.

\(G_d\ni z\ne0\Longrightarrow E_d(K)\not\simeq0\).

Source: derived here. -/
theorem positiveDiskPair_not_contractible_of_interior (z : G) (hz : z ≠ 0) :
    ¬Nonempty (Homotopy (𝟙 E) 0) := by
  rintro ⟨h⟩
  have hh := h.homologyMap_eq 1
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hh
  have hc := congrArg (fun f => f (positiveDiskPairHomologySection R d M N z)) hh
  exact positiveDiskPairHomologySection_ne_zero R d M N z hz hc

end exteriorPower
