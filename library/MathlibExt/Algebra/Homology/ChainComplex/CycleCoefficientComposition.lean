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

Let \(C,D,E\) be abelian, \(F:C\to D\) and \(G:D\to E\) additive, \(K\) a complex
of shape \(c\), and \(i\) a degree. Write \(FK\) and \(G(FK)\) for the native
prolongations to complexes. The composite `F ⋙ G` applies \(F\) first and \(G\)
second, so it is \(G\circ F\) in ordinary notation.
For an additive coefficient functor \(T\) and a complex \(L\), define
\(\kappa_{T,L,i}:=\mathrm{cycleCoefficientComparison}\ T\ L\ i:TZ_i(L)\to Z_i(TL)\),
the native outgoing-kernel comparison.
Let \(e_K:=\mathrm{coefficientComplexCompositionIso}\ F\ G\ K\) be the native
identity-component chart \(G(FK)\simeq(G\circ F)K\).
The equation is
\[
G(\kappa_{F,K,i});\kappa_{G,FK,i};Z_i(e_K.\mathrm{hom})
  =\kappa_{G\circ F,K,i}.
\]
Neither kernel preservation nor homology preservation is a hypothesis. -/
@[reassoc]
theorem cycleCoefficientComparison_comp :
    G.map (cycleCoefficientComparison F K i) ≫
      cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj K) i ≫
        HomologicalComplex.cyclesMap (coefficientComplexCompositionIso F G K).hom i =
      cycleCoefficientComparison (F ⋙ G) K i := by
  apply (cancel_mono ((((F ⋙ G).mapHomologicalComplex c).obj K).iCycles i)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    cycleCoefficientComparison_iCycles_assoc, cycleCoefficientComparison_iCycles]
  rw [← G.map_comp_assoc, cycleCoefficientComparison_iCycles]
  change G.map (F.map (K.iCycles i)) ≫ 𝟙 _ = G.map (F.map (K.iCycles i))
  exact Category.comp_id _

variable (H : C ⥤ E) [H.Additive]

/-- A natural coefficient isomorphism identifies the composite comparison with its target.

Let \(C,D,E\) be abelian, \(F:C\to D\), \(G:D\to E\), and
\(H:C\to E\) additive, \(K\) a complex of shape \(c\), and
\(e:G\circ F\simeq H\). Write \(\kappa_{T,L,i}:TZ_i(L)\to Z_i(TL)\)
for the kernel comparison, and \(\alpha_K:G(FK)\simeq HK\) for the
prolongation isomorphism induced by \(e\). The two composites are
\[
e_{Z_i(K)};\kappa_{H,K,i}
 =G(\kappa_{F,K,i});\kappa_{G,FK,i};Z_i(\alpha_K.\mathrm{hom}).
\]
Both maps have source \(G(FZ_i(K))\) and target \(Z_i(HK)\). -/
@[reassoc]
theorem cycleCoefficientComparison_comp_iso (e : F ⋙ G ≅ H) :
    e.hom.app (K.cycles i) ≫ cycleCoefficientComparison H K i =
      G.map (cycleCoefficientComparison F K i) ≫
        cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj K) i ≫
          HomologicalComplex.cyclesMap
            ((Functor.mapHomologicalComplexCompIso e c).app K).hom i := by
  apply (cancel_mono (((H.mapHomologicalComplex c).obj K).iCycles i)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    cycleCoefficientComparison_iCycles]
  have hα :
      ((Functor.mapHomologicalComplexCompIso e c).app K).hom.f i =
        e.hom.app (K.X i) := rfl
  rw [hα]
  change e.hom.app (K.cycles i) ≫ H.map (K.iCycles i) =
    G.map (cycleCoefficientComparison F K i) ≫
      cycleCoefficientComparison G ((F.mapHomologicalComplex c).obj K) i ≫
        ((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K)).iCycles i ≫
          e.hom.app (K.X i)
  rw [cycleCoefficientComparison_iCycles_assoc G ((F.mapHomologicalComplex c).obj K) i]
  rw [← Category.assoc, ← G.map_comp, cycleCoefficientComparison_iCycles]
  exact (e.hom.naturality (K.iCycles i)).symm

end HomologicalComplex
