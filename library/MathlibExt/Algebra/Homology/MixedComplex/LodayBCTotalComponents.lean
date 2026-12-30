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

public import MathlibExt.Algebra.Homology.MixedComplex.LodayBCCoordinateLaws

/-!
# Horizontal and vertical total components in BC coordinates

For a mixed complex M in a preadditive category with zero object whose BC and Connes bicomplexes
admit totalization (for instance when the category has finite coproducts), the
BC-to-Connes total isomorphism V intertwines horizontal and vertical total maps separately. The
BC columns store unsigned b, while totalization multiplies the column-p vertical component by
(-1)^p.

The separate comparison squares are the native
`HomologicalComplex₂.total.mapAux.mapMap_D₁` and `mapMap_D₂` laws.

The total components D₁,D₂ therefore satisfy D₁≫D₂+D₂≫D₁=0. Their sum is the total differential,
and V identifies total homology in each degree where the BC total homology exists; the Connes
total homology in that degree then exists as well.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomologicalComplex HomologicalComplex₂

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Limits.HasZeroObject C]
  (M : MixedComplex C) [M.lodayBCBicomplex.HasTotal (ComplexShape.down ℕ)]

/-- Let C be preadditive with a zero object, in object/morphism universes u,v, and M a mixed complex
with underlying nonnegative chain differential b and degree-raising operator B. Let C_can be its
Connes bicomplex and C_BC its full column-sign coordinate model. Assume C_BC has a totalization
(in particular, C may have finite coproducts). For i,j,k∈ℕ,
D₁^BC(i,j)≫D₂^BC(j,k)+D₂^BC(i,j)≫D₁^BC(j,k)=0. The vertical totalization sign converts the
commuting column square into this anticommutation law. -/
theorem lodayBCTotal_D₁_D₂ (i j k : ℕ) :
    M.lodayBCBicomplex.D₁ (ComplexShape.down ℕ) i j ≫ M.lodayBCBicomplex.D₂ (ComplexShape.down ℕ) j k +
      M.lodayBCBicomplex.D₂ (ComplexShape.down ℕ) i j ≫ M.lodayBCBicomplex.D₁ (ComplexShape.down ℕ) j k = 0 := by
  rw [M.lodayBCBicomplex.D₁_D₂]
  exact neg_add_cancel _

/-- Let C be preadditive with a zero object, in object/morphism universes u,v, and M a mixed complex
with underlying nonnegative chain differential b and degree-raising operator B. Let C_can be its
Connes bicomplex and C_BC its full column-sign coordinate model. Assume C_BC and C_can have
totalizations (in particular, C may have finite coproducts) and that Tot(C_BC) has homology at
n∈ℕ. Then Tot(C_can) has homology at n, transported along the chain isomorphism V, and V induces
H_n(Tot(C_BC))≅H_n(Tot(C_can)). The case where both homology objects are assumed to exist is a
special case. No homology in other degrees is required for this comparison. -/
def lodayBCTotalHomologyIso [M.connesBicomplex.HasTotal (ComplexShape.down ℕ)] (n : ℕ)
    [(M.lodayBCBicomplex.total (ComplexShape.down ℕ)).HasHomology n] :
    haveI : (M.connesBicomplex.total (ComplexShape.down ℕ)).HasHomology n :=
      ShortComplex.hasHomology_of_iso
        ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n).mapIso
          M.lodayBCTotalIso)
    (M.lodayBCBicomplex.total (ComplexShape.down ℕ)).homology n ≅
      (M.connesBicomplex.total (ComplexShape.down ℕ)).homology n :=
  haveI : (M.connesBicomplex.total (ComplexShape.down ℕ)).HasHomology n :=
    ShortComplex.hasHomology_of_iso
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) n).mapIso
        M.lodayBCTotalIso)
  HomologicalComplex.homologyMapIso M.lodayBCTotalIso n

end MixedComplex
