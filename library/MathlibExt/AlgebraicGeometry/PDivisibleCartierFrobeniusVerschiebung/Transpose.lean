/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.TowerChange
public import MathlibExt.AlgebraicGeometry.CartierDualTowerMap
public import MathlibExt.AlgebraicGeometry.PDivisibleCartierFrobeniusVerschiebung.Transport

/-!
# Verschiebung as the transpose of relative Frobenius

Let `D` be a fully faithful contravariant functor, `P` an endofunctor, and suppose `P(D X)`
is naturally isomorphic to `D(P X)`. A natural map `F : 𝟭 _ ⟶ P` has a transpose `V : P ⟶ 𝟭 _`
whose dual at `X` is `F` at `D X` followed by the comparison. For finite locally free
commutative group schemes over a commutative ring of prime characteristic `p`, Cartier duality
and Frobenius base change give Verschiebung as the transpose of relative Frobenius.
-/

@[expose] public noncomputable section

namespace MathlibExt.CartierFV

open _root_.AlgebraicGeometry _root_.CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry PDivisibleGroupSchemes PDivisibleCartierTowerModels
open PDivisibleCartierFrobeniusVerschiebung PDivisibleCartierGroupMaps PDivisibleBaseChangeModels
open FiniteLocallyFreeCommAffineGroupSchemeCat
open scoped _root_.CategoryTheory.Obj

section Transpose

variable {C : Type*} [Category C] (D : Cᵒᵖ ⥤ C) [D.Full] [D.Faithful] (P : C ⥤ C)
    (e : D ⋙ P ≅ P.op ⋙ D) (F : 𝟭 C ⟶ P)

/-- Naturality of the transposed transformation. -/
def transposeNat : P ⟶ 𝟭 C where
  app := coordF D P P e.symm F
  naturality X Y f := by
    apply Quiver.Hom.op_inj
    apply D.map_injective
    simp only [Functor.id_map, op_comp, D.map_comp]
    rw [coordF_eq D P P e.symm F Y, coordF_eq D P P e.symm F X]
    simp only [Iso.symm_inv]
    have he : P.map (D.map f.op) ≫ e.hom.app (op X) =
      e.hom.app (op Y) ≫ D.map (P.map f).op := e.hom.naturality f.op
    have hF : D.map f.op ≫ F.app (D.obj (op X)) =
      F.app (D.obj (op Y)) ≫ P.map (D.map f.op) := F.naturality (D.map f.op)
    rw [Category.assoc, ← he, ← Category.assoc, ← hF, Category.assoc]

/-- A transposed natural transformation together with its defining duality equation. -/
structure Transposed where
  /-- The morphism out of the scalar extension. -/
  hom : P ⟶ 𝟭 C
  /-- Dualization recovers the original transformation on dual objects. -/
  spec (X : C) : D.map (hom.app X).op = F.app (D.obj (op X)) ≫ e.hom.app (op X)

/-- Full faithfulness gives the natural transpose and its characteristic equation. -/
def transposePair : Transposed D P e F where
  hom := transposeNat D P e F
  spec := coordF_eq D P P e.symm F

end Transpose

variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p]

/-- The absolute Frobenius of the base affine scheme. -/
abbrev frobBase : Spec (.of R) ⟶ Spec (.of R) := frobeniusBase p (primeFieldBase p R)
/-- Pullback of finite group schemes along the absolute Frobenius of their base. -/
abbrev frobPull := pullGroups R R (frobBase p R)

/-- The relative Frobenius on group objects of a scheme slice. -/
def grpFrob (U : Over (Spec (.of (ZMod p)))) :
    𝟭 (Grp (Over U.left)) ⟶ (Over.pullback (frobeniusBase p U)).mapGrp :=
  Functor.mapGrpIdIso.inv ≫ Functor.mapGrpNatTrans (relativeNat p U)

/-- The relative Frobenius of a finite commutative group scheme over the given base. -/
def finiteFrobenius : 𝟭 (Groups R) ⟶ frobPull p R where
  app X := ObjectProperty.homMk (ObjectProperty.homMk
    ((grpFrob p (primeFieldBase p R)).app X.obj.obj))
  naturality X Y f := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (grpFrob p (primeFieldBase p R)).naturality f.hom.hom

/-- The underlying component is exactly the scheme pullback lift. -/
theorem finiteFrobenius_underlying (X : Groups R) :
    ((finiteFrobenius p R).app X).hom.hom.hom.hom =
      (relativeNat p (primeFieldBase p R)).app X.obj.obj.X := Category.id_comp _

/-- Cartier-transposed Frobenius together with its characteristic equation. -/
def finitePair : Transposed (cartierDualFunctor R) (frobPull p R)
    (frobeniusDualChange (p := p) (R := R)) (finiteFrobenius p R) :=
  transposePair _ _ _ _

/-- The finite Verschiebung, defined by its Cartier dual rather than an inverse Frobenius. -/
abbrev finiteVerschiebung := (finitePair p R).hom

/-- The dual of Verschiebung is relative Frobenius followed by the base-change comparison. -/
theorem dual_verschiebung (X : Groups R) :
    (cartierDualFunctor R).map ((finitePair p R).hom.app X).op =
      (finiteFrobenius p R).app ((cartierDualFunctor R).obj (op X)) ≫
        (frobeniusDualChange (p := p) (R := R)).hom.app (op X) := (finitePair p R).spec X

end MathlibExt.CartierFV
