/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.FunctorialPathAugmentation

/-!
# Canonical kernels on functorial path augmentations

Every actual cochain-arrow square induces the native map of the canonical
kernels of its augmented comparisons. These maps form a functor and retain
the original kernel inclusions as a natural transformation.

The previously computed Isomorphism with `mappingCone g ⟦-1⟧` transports those
same kernel maps to an actual cone-model functor. Its identity, composition
and coefficient squares come from the native kernel maps and the computed
Isomorphisms. No Isomorphism outcome is supplied as an assumption.

Construction requires preadditivity, binary biproducts and limits of parallel
pair diagrams. These are finite limit hypotheses; category universes are
independent. K-injectivity conclusions remain separate.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [HasLimitsOfShape WalkingParallelPair C]

/-- **The actual canonical kernel functor.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams. Let `A` be the actual Arrow augmentation functor and
write `f_g=(g,p_J)` for the augmented comparison of `g : I ⟶ J`.

The functor has object \(K(g)=\ker(f_g)\). Its map on an actual arrow
square is the native `kernel.map` of the computed augmented square, using
its source map and its original target map.

Source: derived here. -/
def injectiveModelKernelFunctor : Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj g := kernel (injectiveModelFibration g.hom)
  map {g g'} s :=
    kernel.map (injectiveModelFibration g.hom) (injectiveModelFibration g'.hom)
      ((injectiveModelAugmentationFunctor (C := C)).map s).left
      ((injectiveModelAugmentationFunctor (C := C)).map s).right
      (((injectiveModelAugmentationFunctor (C := C)).map s).w.symm)
  map_id g := by
    apply kernel.hom_ext
    simp [Category.assoc]
  map_comp s t := by
    apply kernel.hom_ext
    simp [Category.assoc, Functor.map_comp]

/-- **The actual augmented source diagram.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams. For each actual arrow `g : I ⟶ J`, let `P(J)` be the
contractible target path and `A(g)` its augmented arrow.

The functor has object \(E(g)=I\oplus P(J)\) and actual source-map
component of `A` on every coefficient square. It uses the native comma
projection, retaining all identities and compositions.

Source: derived here. -/
def injectiveModelAugmentationSourceFunctor :
    Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ :=
  injectiveModelAugmentationFunctor (C := C) ⋙
    Comma.fst (𝟭 (CochainComplex C ℤ)) (𝟭 (CochainComplex C ℤ))

/-- **The original canonical kernel inclusions are natural.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams. Use the actual kernel functor `K` and augmented source
functor `E` above for all integer-indexed cochain arrows.

The original maps \(\iota_g:K(g)\to E(g)\) give a natural transformation
\(\iota:K\to E\). Every square is the native characteristic equation
of `kernel.map` for the actual augmented coefficient square.

Source: derived here. -/
def injectiveModelKernelFunctorInclusion :
    injectiveModelKernelFunctor (C := C) ⟶
      injectiveModelAugmentationSourceFunctor (C := C) where
  app g := kernel.ι (injectiveModelFibration g.hom)
  naturality {g g'} s := by
    simp [injectiveModelKernelFunctor, injectiveModelAugmentationSourceFunctor,
      Category.assoc]

/-- **The computed cone models retain the actual kernel maps.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams. For every actual arrow `g : I ⟶ J`, let
\(e_g:K(g)\cong\operatorname{Cone}(g)[-1]\) be the previously computed
canonical kernel Isomorphism, and let `K` be the actual kernel functor.

The object is \(V(g)=\operatorname{Cone}(g)[-1]\). On a square `s:g ⟶ g'`,
its actual map is \(e_{g'}\circ K(s)\circ e_g^{-1}\). Identities and
compositions follow from the computed Isos and the native kernel functor.

Source: derived here. -/
def injectiveModelCanonicalConeFunctor :
    Arrow (CochainComplex C ℤ) ⥤ CochainComplex C ℤ where
  obj g := (mappingCone g.hom)⟦(-1 : ℤ)⟧
  map {g g'} s :=
    (injectiveModelFibrationKernelIso g.hom).inv ≫
      (injectiveModelKernelFunctor (C := C)).map s ≫
        (injectiveModelFibrationKernelIso g'.hom).hom
  map_id g := by
    simp only [Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp s t := by
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The computed canonical kernel Isos are coefficient-natural.**

**Hypotheses.** Let `C` be preadditive with binary biproducts and limits of
parallel-pair diagrams. Use the actual kernel functor `K`, cone-model functor
`V`, and computed components \(e_g:K(g)\cong V(g)\) above.

These same components give \(e:K\cong V\). For every actual coefficient
square `s:g ⟶ g'`, the exact equation is
\(e_{g'}\circ K(s)=V(s)\circ e_g\). Native functoriality consequently
retains arbitrary coefficient diagrams and actual arrow Isomorphisms.

Source: derived here. -/
def injectiveModelKernelConeFunctorIso :
    injectiveModelKernelFunctor (C := C) ≅ injectiveModelCanonicalConeFunctor (C := C) :=
  NatIso.ofComponents (fun g => injectiveModelFibrationKernelIso g.hom) (by
    intro g g' s
    simp [injectiveModelCanonicalConeFunctor, Category.assoc])

end CochainComplex
