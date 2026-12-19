/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientKernelComparison

/-!
# Composition of coefficient maps on cycles

The cycle comparison for two successive coefficient functors agrees with the
comparison for their composite. The equality uses the native prolongation
composition isomorphism and remains valid when neither functor preserves kernels
or homology. A natural coefficient isomorphism transports that equality without
introducing an extra comparison factory.

The functor composite `F ⋙ G` applies `F` first and `G` second, so it is
`G ∘ F` in ordinary function notation. Morphisms use diagrammatic
composition: `f ≫ g` applies `f` before `g`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable {E : Type u₃} [Category.{v₃} E] [Abelian E]
variable {ι : Type*} {c : ComplexShape ι}
variable (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
variable (K : HomologicalComplex C c) (i : ι)

/-- The native prolongation composition chart identifies the twice-mapped complex.

It sends \(G(FK)\) to \((G\mathbin{\circ}F)K\) using identity component maps. -/
noncomputable abbrev coefficientComplexCompositionIso :
    (G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K) ≅
      ((F ⋙ G).mapHomologicalComplex c).obj K :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app K

/-- Successive coefficient-cycle comparisons equal the comparison for the composite.

The exact equation is \(G(\kappa_F)\kappa_G Z(e)=\kappa_{FG}\),
where \(e\) is the native prolongation chart. No preservation premise is needed. -/
@[reassoc]
theorem cycleCoefficientComparison_comp :
    G.map (cycleCoefficientComparison F K i) ≫
      cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj K) i ≫
        HomologicalComplex.cyclesMap (coefficientComplexCompositionIso F G K).hom i =
      cycleCoefficientComparison (F ⋙ G) K i := by
  apply (cancel_mono (((F ⋙ G).mapHomologicalComplex c).obj K).iCycles i).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    cycleCoefficientComparison_iCycles_assoc, cycleCoefficientComparison_iCycles]
  rw [← G.map_comp_assoc, cycleCoefficientComparison_iCycles]
  simp only [coefficientComplexCompositionIso, Category.comp_id]

variable (H : C ⥤ E) [H.Additive]

/-- A natural coefficient isomorphism identifies the composite comparison with its target.

For \(e:FG\simeq H\), the equation compares the actual component
\(e_{Z_i(K)}\) with the cycle map of the prolongation isomorphism. -/
@[reassoc]
theorem cycleCoefficientComparison_comp_iso (e : F ⋙ G ≅ H) :
    e.hom.app (K.cycles i) ≫ cycleCoefficientComparison H K i =
      G.map (cycleCoefficientComparison F K i) ≫
        cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj K) i ≫
          HomologicalComplex.cyclesMap
            ((Functor.mapHomologicalComplexCompIso e c).app K).hom i := by
  apply (cancel_mono (((H.mapHomologicalComplex c).obj K).iCycles i)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    cycleCoefficientComparison_iCycles_assoc, cycleCoefficientComparison_iCycles]
  rw [← G.map_comp_assoc, cycleCoefficientComparison_iCycles]
  exact (e.hom.naturality (K.iCycles i)).symm

end HomologicalComplex
