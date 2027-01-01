/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.ChainMap
public import MathlibExt.AlgebraicTopology.SimplicialObject.EilenbergZilber.ChainMap
import Mathlib.Tactic

/-!
# Product chains of topological spaces
-/

@[expose] public noncomputable section
open CategoryTheory Limits MonoidalCategory HomologicalComplex Functor
open scoped TensorProduct Simplicial
namespace AlgebraicTopology.SingularSlant
universe u
variable (R : Type u) [CommRing R]

private abbrev unitMod := ModuleCat.of R R
private abbrev copies := sigmaConst.{u}.obj (unitMod R)

private def basisIso (T : Type u) : (copies R).obj T ≅ (ModuleCat.free R).obj T :=
  (colimit.isColimit _).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit R R T)

private lemma basis_leg {T : Type u} (t : T) :
    Sigma.ι (fun _ : T => unitMod R) t ≫ (basisIso R T).hom =
      ModuleCat.ofHom (Finsupp.lsingle t) :=
  (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (ModuleCat.finsuppCoconeIsColimit R R T) ⟨t⟩

private def basisNat : copies R ≅ ModuleCat.free R :=
  NatIso.ofComponents (basisIso R) fun {S T} f => by
    apply Sigma.hom_ext; intro s
    change Sigma.ι _ s ≫ Sigma.map' f _ ≫ _ = _
    rw [Sigma.ι_comp_map'_assoc, Category.id_comp, basis_leg, ← Category.assoc, basis_leg]
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    exact (ModuleCat.free_map_apply f s).symm

private abbrev sing (X : TopCat.{u}) := TopCat.toSSet.obj X
private abbrev simplices (X : TopCat.{u}) := sing X ⋙ copies R
private abbrev freeFunctor := (Functor.whiskeringRight SimplexCategoryᵒᵖ (Type u) (ModuleCat R)).obj
  (ModuleCat.free R)

private def simplexProduct (X Y : TopCat.{u}) : simplices R (TopCat.of (X × Y)) ≅
    simplices R X ⊗ simplices R Y :=
  isoWhiskerLeft _ (basisNat R) ≪≫ isoWhiskerRight
    (CartesianMonoidalCategory.prodComparisonIso TopCat.toSSet X Y) (ModuleCat.free R) ≪≫
    (Functor.Monoidal.μIso (freeFunctor R) (sing X) (sing Y)).symm ≪≫
    ((isoWhiskerLeft (sing X) (basisNat R).symm) ⊗ᵢ (isoWhiskerLeft (sing Y) (basisNat R).symm))

abbrev chains (X : TopCat.{u}) :=
  ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj X

/-- **The singular chains of a product map to the tensor of the factor chains.**
Each singular simplex in $X\times Y$ determines its two coordinate simplices. After taking
free modules on simplices, apply the Alexander–Whitney map to the resulting simplicial
modules. The source is the singular chain complex of the actual product space.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for the slant products. The singular-chain comparison uses
the Alexander–Whitney construction, rather than identifying product chains with tensor chains. -/
@[no_expose] def toTensor (X Y : TopCat.{u}) : chains R (TopCat.of (X × Y)) ⟶
    HomologicalComplex.tensorObj (chains R X) (chains R Y) :=
  (alternatingFaceMapComplex _).map (simplexProduct R X Y).hom ≫
    AlexanderWhitney.alternatingMap (simplices R X) (simplices R Y)

@[no_expose] def fromTensor (X Y : TopCat.{u}) :
    HomologicalComplex.tensorObj (chains R X) (chains R Y) ⟶ chains R (TopCat.of (X × Y)) :=
  EilenbergZilber.alternatingMap (simplices R X) (simplices R Y) ≫
    (alternatingFaceMapComplex _).map (simplexProduct R X Y).inv

end AlgebraicTopology.SingularSlant
