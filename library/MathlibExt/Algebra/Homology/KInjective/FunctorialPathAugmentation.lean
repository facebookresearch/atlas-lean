/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.ContractiblePathAugmentation
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Functorial contractible paths and coefficient diagrams

The actual path `P(J)=mappingCone (𝟙 (J⟦-1⟧))` is a functor of the target
complex. Its maps are native strict cone maps. The native third-map identity
and actual shift cancellation prove naturality of the original path projection.

An arbitrary coefficient diagram and coefficient transformation therefore
retain their projection squares after applying this path functor. The same
data give a functor on all cochain arrows: a comparison `g : I ⟶ J` is sent
to its actual augmented comparison `(g,p_J)`, and a commuting coefficient square
is sent to its computed biproduct square. Isomorphisms are transported by this
actual functor.

Only preadditivity and binary biproducts are required. Category universes and
coefficient-index category universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uB vB

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

private def functorialPathShiftCancel :
    shiftFunctor (CochainComplex C ℤ) (-1 : ℤ) ⋙
      shiftFunctor (CochainComplex C ℤ) (1 : ℤ) ≅ 𝟭 (CochainComplex C ℤ) :=
  shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) (1 : ℤ) (by decide)

/-- **The actual target-path functor.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and independent
carrier and morphism universes. All cochain complexes are indexed by `ℤ`.

The functor has object \(P(J)=\operatorname{Cone}(\operatorname{id}_{J[-1]})\).
For a cochain map \(b:J\to J'\), its map is the native strict cone map
with both coefficient maps \(b[-1]\). The actual native cone-map identity
and composition laws prove the two functor laws.

Source: derived here. -/
def injectiveModelPathFunctor : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj J := injectiveModelPath J
  map {J J'} b :=
    mappingCone.map (𝟙 (J⟦(-1 : ℤ)⟧)) (𝟙 (J'⟦(-1 : ℤ)⟧))
      (b⟦(-1 : ℤ)⟧') (b⟦(-1 : ℤ)⟧') (by simp)
  map_id J := by
    simp only [Functor.map_id, mappingCone.map_id]
  map_comp b c := by
    simp only [Functor.map_comp]
    rw [mappingCone.map_comp] <;> simp

/-- **The original path projection is natural.**

**Hypotheses.** Let `C` be preadditive with binary biproducts. Let `P` be
the actual path functor above, and for every complex `J` let `p_J:P(J) ⟶ J`
be the original third cone-triangle map followed by native shift cancellation.

These same maps give \(p:P\to\operatorname{Id}\). For every actual map
\(b:J\to J'\), the square \(p_{J'}\circ P(b)=b\circ p_J\) holds
as an equality of cochain maps.

Source: derived here. -/
def injectiveModelPathFunctorProjection :
    injectiveModelPathFunctor (C := C) ⟶ 𝟭 (CochainComplex C ℤ) where
  app J := injectiveModelPathProjection J
  naturality {J J'} b := by
    have hm : (injectiveModelPathFunctor (C := C)).map b ≫
        (mappingCone.triangle (𝟙 (J'⟦(-1 : ℤ)⟧))).mor₃ =
        (mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
          (b⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' := by
      change mappingCone.map (𝟙 (J⟦(-1 : ℤ)⟧)) (𝟙 (J'⟦(-1 : ℤ)⟧))
          (b⟦(-1 : ℤ)⟧') (b⟦(-1 : ℤ)⟧') (by simp) ≫ _ = _
      rw [mappingCone.map_eq_mapOfHomotopy]
      exact mappingCone.triangleMapOfHomotopy_comm₃ (Homotopy.ofEq (by simp))
    have hn : (b⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
        ((functorialPathShiftCancel (C := C)).app J').hom =
        ((functorialPathShiftCancel (C := C)).app J).hom ≫ b :=
      (functorialPathShiftCancel (C := C)).hom.naturality b
    change (injectiveModelPathFunctor (C := C)).map b ≫
        ((mappingCone.triangle (𝟙 (J'⟦(-1 : ℤ)⟧))).mor₃ ≫
          ((functorialPathShiftCancel (C := C)).app J').hom) =
      ((mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
        ((functorialPathShiftCancel (C := C)).app J).hom) ≫ b
    calc
      _ = ((injectiveModelPathFunctor (C := C)).map b ≫
          (mappingCone.triangle (𝟙 (J'⟦(-1 : ℤ)⟧))).mor₃) ≫
          ((functorialPathShiftCancel (C := C)).app J').hom := (Category.assoc _ _ _).symm
      _ = ((mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
          (b⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧') ≫
          ((functorialPathShiftCancel (C := C)).app J').hom :=
        congrArg (fun t => t ≫ ((functorialPathShiftCancel (C := C)).app J').hom) hm
      _ = (mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
          ((b⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
            ((functorialPathShiftCancel (C := C)).app J').hom) := Category.assoc _ _ _
      _ = (mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
          (((functorialPathShiftCancel (C := C)).app J).hom ≫ b) :=
        congrArg (fun t => (mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫ t) hn
      _ = ((mappingCone.triangle (𝟙 (J⟦(-1 : ℤ)⟧))).mor₃ ≫
          ((functorialPathShiftCancel (C := C)).app J).hom) ≫ b :=
        (Category.assoc _ _ _).symm

/-- **Path projections commute with arbitrary coefficient transformations.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let `B` be an
independent indexing category, let `Φ,Ψ : B ⥤ CochainComplex C ℤ`, and let
`α : Φ ⟶ Ψ` be an arbitrary actual coefficient transformation.

With `P` and its original projection `p`, the exact coefficient square is
\(p_\Psi\circ P(\alpha)=\alpha\circ p_\Phi\) as a natural transformation
from \(\Phi P\) to \(\Psi\). The native whiskers retain all diagram maps.

Source: derived here. -/
@[reassoc]
theorem injectiveModelPathFunctorProjection_coefficient_naturality
    {B : Type uB} [Category.{vB} B] (Φ Ψ : B ⥤ CochainComplex C ℤ) (α : Φ ⟶ Ψ) :
    Functor.whiskerRight α (injectiveModelPathFunctor (C := C)) ≫
        Functor.whiskerLeft Ψ (injectiveModelPathFunctorProjection (C := C)) =
      Functor.whiskerLeft Φ (injectiveModelPathFunctorProjection (C := C)) ≫ α := by
  apply NatTrans.ext'
  funext b
  exact (injectiveModelPathFunctorProjection (C := C)).naturality (α.app b)

/-- **Every actual cochain-arrow square has an augmented square.**

**Hypotheses.** Let `C` be preadditive with binary biproducts. Regard actual
cochain maps as objects of the native arrow category and commuting squares as
its morphisms. Let `P` and `p` be the actual path functor and projection above.

The augmentation functor sends \(g:I\to J\) to
\(f_g=(g,p_J):I\oplus P(J)\to J\). A square with maps \(a,b\)
is sent to the actual square with source map \(a\oplus P(b)\) and target
map \(b\). Its laws retain identities, compositions and isomorphisms.

Source: derived here. -/
def injectiveModelAugmentationFunctor :
    Arrow (CochainComplex C ℤ) ⥤ Arrow (CochainComplex C ℤ) where
  obj g := Arrow.mk (injectiveModelFibration g.hom)
  map {g g'} s := Arrow.homMk
    (biprod.map s.left ((injectiveModelPathFunctor (C := C)).map s.right)) s.right (by
      apply biprod.hom_ext'
      · simpa [injectiveModelFibration, Category.assoc] using s.w
      · simpa [injectiveModelFibration, Category.assoc] using
          (injectiveModelPathFunctorProjection (C := C)).naturality s.right)
  map_id g := by
    apply Arrow.hom_ext _ _ <;> simp
  map_comp s t := by
    apply Arrow.hom_ext _ _ <;> simp

end CochainComplex
