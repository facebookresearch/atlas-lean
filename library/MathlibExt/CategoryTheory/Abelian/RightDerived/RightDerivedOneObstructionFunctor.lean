/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneObstructionSequence
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The first-derived obstruction functor and its natural short exact sequence

For a left-exact additive \(F:C\to D\), native second-arrow, arrow-mapping
and cokernel functors give \(S\mapsto\operatorname{coker}(F(S.g))\) on original
short complexes. The original first-object projection gives \(R^1F(S.X_1)\);
native first-arrow image maps give \(\operatorname{im}(R^1F(S.f))\).

For an indexed family of actual short exact sequences, the original
obstruction inclusions and first-derived image projections are natural
transformations. They form a genuinely short exact complex in the functor
category. Evaluation recovers the original objectwise obstruction sequences.
The obstruction functor also varies naturally with the coefficient functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uJ vJ

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- **The actual first-derived obstruction functor.** For the same
coefficient \(F\), the native second-arrow and cokernel functors give
\(Q_F(S)=\operatorname{coker}(F(S.g))\) on all original short complexes.
The morphisms retain the original second and third component maps.

Source: derived here. -/
def rightDerivedOneObstructionFunctor : ShortComplex C ⥤ D :=
  ShortComplex.gFunctor ⋙ F.mapArrow ⋙ coker

/-- **The obstruction functor uses the existing original cokernel map.**
For \(\phi:S\to T\), its functor map equals the published native cokernel map
of \(F(\phi_2),F(\phi_3)\). This binds the functor to the original source maps.

Source: derived here. -/
theorem rightDerivedOneObstructionFunctor_map {S T : ShortComplex C} (φ : S ⟶ T) :
    F.rightDerivedOneObstructionFunctor.map φ = F.nativeInjectiveCokernelMap φ := by
  apply (cancel_epi (cokernel.π (F.map S.g))).mp
  change cokernel.π (F.map S.g) ≫
      cokernel.map (F.map S.g) (F.map T.g) (F.map φ.τ₂) (F.map φ.τ₃) _ =
    cokernel.π (F.map S.g) ≫ F.nativeInjectiveCokernelMap φ
  rw [nativeInjectiveCokernelMap_projection]
  exact cokernel.π_desc _ _ _

/-- **The actual first-derived first-object functor.** The native
short-complex first-object projection followed by \(R^1F\) gives
\(A_F(S)=R^1F(S.X_1)\), with the original first component maps.

Source: derived here. -/
def rightDerivedOneFirstObjectFunctor : ShortComplex C ⥤ D :=
  ShortComplex.π₁ ⋙ F.rightDerived 1

def firstDerivedArrowFunctor : ShortComplex C ⥤ Arrow D :=
  ShortComplex.fFunctor ⋙ (F.rightDerived 1).mapArrow

/-- **The actual residual first-derived image functor.** The native image
maps of the original first-arrow diagram give
\(I_F(S)=\operatorname{im}(R^1F(S.f))\). Identity and composition are those
of the native arrow and image maps.

Source: derived here. -/
def rightDerivedOneResidualImageFunctor : ShortComplex C ⥤ D where
  obj S := image ((F.rightDerived 1).map S.f)
  map φ := image.map ((firstDerivedArrowFunctor F).map φ)
  map_id S := by
    change image.map ((firstDerivedArrowFunctor F).map (𝟙 S)) = 𝟙 _
    rw [(firstDerivedArrowFunctor F).map_id, image.map_id]
  map_comp φ ψ := by
    change image.map ((firstDerivedArrowFunctor F).map (φ ≫ ψ)) =
      image.map ((firstDerivedArrowFunctor F).map φ) ≫
        image.map ((firstDerivedArrowFunctor F).map ψ)
    rw [(firstDerivedArrowFunctor F).map_comp, image.map_comp]

/-- **The actual residual-image projection is natural.** The original
native projections \(R^1F(S.X_1)\to\operatorname{im}(R^1F(S.f))\) form a
natural transformation on the category of original short complexes.

Source: derived here. -/
def rightDerivedOneResidualImageProjection :
    F.rightDerivedOneFirstObjectFunctor ⟶ F.rightDerivedOneResidualImageFunctor where
  app S := factorThruImage ((F.rightDerived 1).map S.f)
  naturality φ := (image.factor_map ((firstDerivedArrowFunctor F).map φ)).symm

variable {J : Type uJ} [Category.{vJ} J]

/-- **The actual indexed obstruction inclusion is natural.** Let
\(\Sigma:J\to\operatorname{ShortComplex}(C)\) have actual short exact
\(\Sigma(j)\) for every \(j\). The original inclusions give a natural
transformation \(Q_F\Sigma\to A_F\Sigma\).

Source: derived here. -/
def rightDerivedOneIndexedObstructionInclusion (Σ : J ⥤ ShortComplex C)
    (hΣ : ∀ j : J, (Σ.obj j).ShortExact) :
    Σ ⋙ F.rightDerivedOneObstructionFunctor ⟶ Σ ⋙ F.rightDerivedOneFirstObjectFunctor where
  app j := F.rightDerivedOneObstructionInclusion (Σ.obj j) (hΣ j)
  naturality u := by
    change F.rightDerivedOneObstructionFunctor.map (Σ.map u) ≫
        F.rightDerivedOneObstructionInclusion _ _ =
      F.rightDerivedOneObstructionInclusion _ _ ≫ (F.rightDerived 1).map (Σ.map u).τ₁
    rw [rightDerivedOneObstructionFunctor_map]
    exact F.nativeInjectiveCokernelComparison_naturality _ _ (Σ.map u)

private theorem indexedObstruction_projection_zero (Σ : J ⥤ ShortComplex C)
    (hΣ : ∀ j : J, (Σ.obj j).ShortExact) :
    F.rightDerivedOneIndexedObstructionInclusion Σ hΣ ≫
      whiskerLeft Σ F.rightDerivedOneResidualImageProjection = 0 := by
  apply NatTrans.ext
  intro j
  exact (F.rightDerivedOneObstructionSequence (Σ.obj j) (hΣ j)).zero

/-- **The actual natural obstruction short complex.** For an indexed
family of original short exact sequences, its maps are the original
obstruction inclusions and residual-image projections. Its three objects
are the actual functors \(Q_F\Sigma,A_F\Sigma,I_F\Sigma\).

Source: derived here. -/
def rightDerivedOneObstructionDiagram (Σ : J ⥤ ShortComplex C)
    (hΣ : ∀ j : J, (Σ.obj j).ShortExact) : ShortComplex (J ⥤ D) :=
  ShortComplex.mk (F.rightDerivedOneIndexedObstructionInclusion Σ hΣ)
    (whiskerLeft Σ F.rightDerivedOneResidualImageProjection)
    (by exact indexedObstruction_projection_zero F Σ hΣ)

/-- **Evaluation recovers the actual original obstruction sequence.**
For every \(j\), evaluation of the natural obstruction complex is the
short exact sequence constructed from the original \(\Sigma(j)\).

Source: derived here. -/
theorem rightDerivedOneObstructionDiagram_evaluation_shortExact
    (Σ : J ⥤ ShortComplex C) (hΣ : ∀ j : J, (Σ.obj j).ShortExact) (j : J) :
    ((F.rightDerivedOneObstructionDiagram Σ hΣ).map ((evaluation J D).obj j)).ShortExact := by
  change (F.rightDerivedOneObstructionSequence (Σ.obj j) (hΣ j)).ShortExact
  exact F.rightDerivedOneObstructionSequence_shortExact _ _

/-- **The indexed obstruction sequence is genuinely short exact in the functor category.**
For the original indexed family, objectwise native homology preservation
identifies each evaluated homology with the zero homology of the original
obstruction sequence. The inclusion is pointwise monic and projection pointwise epic.

Source: derived here. -/
theorem rightDerivedOneObstructionDiagram_shortExact
    (Σ : J ⥤ ShortComplex C) (hΣ : ∀ j : J, (Σ.obj j).ShortExact) :
    (F.rightDerivedOneObstructionDiagram Σ hΣ).ShortExact := by
  let T := F.rightDerivedOneObstructionDiagram Σ hΣ
  have hzero : IsZero T.homology := by
    rw [IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    intro j
    let E := (evaluation J D).obj j
    have hz : IsZero (T.map E).homology :=
      (T.map E).exact_iff_isZero_homology.mp
        (F.rightDerivedOneObstructionDiagram_evaluation_shortExact Σ hΣ j).exact
    have hobj : IsZero (T.homology.obj j) := hz.of_iso (T.mapHomologyIso E).symm
    exact (IsZero.iff_id_eq_zero _).mp hobj
  apply ShortComplex.ShortExact.mk'
  · exact T.exact_iff_isZero_homology.mpr hzero
  · constructor
    intro X a b hab
    apply NatTrans.ext
    intro j
    exact (cancel_mono (F.rightDerivedOneObstructionInclusion (Σ.obj j) (hΣ j))).mp
      (NatTrans.congr_app hab j)
  · constructor
    intro X a b hab
    apply NatTrans.ext
    intro j
    exact (cancel_epi (factorThruImage ((F.rightDerived 1).map (Σ.obj j).f))).mp
      (NatTrans.congr_app hab j)

variable {F}

/-- **The actual obstruction functor is coefficient-natural.** For
left-exact additive \(F,G\) and \(\alpha:F\to G\), the existing original
cokernel coefficient maps form \(Q_F\to Q_G\). Their naturality is the
original source/coefficient interchange square.

Source: derived here. -/
def rightDerivedOneObstructionFunctorCoefficient
    {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G] (α : F ⟶ G) :
    F.rightDerivedOneObstructionFunctor ⟶ G.rightDerivedOneObstructionFunctor where
  app S := nativeInjectiveCokernelCoefficient α S
  naturality φ := by
    rw [F.rightDerivedOneObstructionFunctor_map, G.rightDerivedOneObstructionFunctor_map]
    exact F.nativeInjectiveCokernelMap_coefficient α φ

/-- **Coefficient identity acts identically on the original obstruction functor.**
For the same \(F\), the natural transformation induced by \(1_F\) is
the identity of \(Q_F\).

Source: derived here. -/
theorem rightDerivedOneObstructionFunctorCoefficient_id :
    rightDerivedOneObstructionFunctorCoefficient (𝟙 F) =
      𝟙 F.rightDerivedOneObstructionFunctor := by
  apply NatTrans.ext
  intro S
  exact nativeInjectiveCokernelCoefficient_id F S

/-- **Coefficient composition acts by composition on the obstruction functor.**
For left-exact additive \(F,G,L\) and composable \(\alpha,\beta\), the
actual obstruction-functor maps preserve \(\beta\circ\alpha\).

Source: derived here. -/
theorem rightDerivedOneObstructionFunctorCoefficient_comp
    {G L : C ⥤ D} [G.Additive] [L.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteLimits L] (α : F ⟶ G) (β : G ⟶ L) :
    rightDerivedOneObstructionFunctorCoefficient (α ≫ β) =
      rightDerivedOneObstructionFunctorCoefficient α ≫
        rightDerivedOneObstructionFunctorCoefficient β := by
  apply NatTrans.ext
  intro S
  exact nativeInjectiveCokernelCoefficient_comp α β S

end CategoryTheory.Functor
