/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactSourceComparisonMap

/-!
# Identity and additivity of exact-source comparison maps

The normalized source comparison sends a zero coefficient to zero and is
additive in the original coefficient transformation. At the identity source
functor it is the native left-unitor map. These laws retain the same specified
cochain readers and do not require preservation of injective objects.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uA vA uB vB uD vD uI

namespace CategoryTheory.Functor.RightDerived

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasInjectiveResolutions B]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : A ⥤ B) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (P : A ⥤ D) [P.Additive] [PreservesFiniteLimits P]
  (F : B ⥤ D) [F.Additive] [PreservesFiniteLimits F]

private def zeroSourceRoute : P.rightDerivedDeltaFunctor ⟶
    CohomologicalDeltaFunctor.precompose S (precompShortExact S) F.rightDerivedDeltaFunctor :=
  CohomologicalDeltaFunctor.homMk A D (fun _ => 0)
    (fun _ _ => by simp only [comp_zero, zero_comp])

private theorem zeroSourceRoute_eq :
    zeroSourceRoute S P F = exactSourceDeltaMap S P F 0 := by
  apply exactSourceDeltaMap_unique S P F 0
  change (0 : P.rightDerived 0 ⟶ S ⋙ F.rightDerived 0) ≫
    (precompTargetZeroIso S F).hom = P.rightDerivedZeroIsoSelf.hom ≫ 0
  simp only [zero_comp, comp_zero]

/-- A zero original coefficient gives the zero comparison in every derived degree. -/
theorem rightDerivedExactSourceMap_zero (n : ℕ) :
    rightDerivedExactSourceMap S P F 0 n = 0 :=
  (congrArg (fun f => CohomologicalDeltaFunctor.Hom.app f n)
    (zeroSourceRoute_eq S P F)).symm

private def sumSourceRoute (α β : P ⟶ S ⋙ F) : P.rightDerivedDeltaFunctor ⟶
    CohomologicalDeltaFunctor.precompose S (precompShortExact S) F.rightDerivedDeltaFunctor :=
  CohomologicalDeltaFunctor.homMk A D
    (fun n => rightDerivedExactSourceMap S P F α n + rightDerivedExactSourceMap S P F β n)
    (fun n Z => by
      have hα := DeltaFunctor.System.comm (exactSourceDeltaMap S P F α).hom n Z
      have hβ := DeltaFunctor.System.comm (exactSourceDeltaMap S P F β).hom n Z
      change (P.rightDerivedDeltaFunctor.connecting n).app Z ≫
          (rightDerivedExactSourceMap S P F α (n + 1)).app Z.obj.X₁ =
        (rightDerivedExactSourceMap S P F α n).app Z.obj.X₃ ≫
          ((CohomologicalDeltaFunctor.precompose S (precompShortExact S)
            F.rightDerivedDeltaFunctor).connecting n).app Z at hα
      change (P.rightDerivedDeltaFunctor.connecting n).app Z ≫
          (rightDerivedExactSourceMap S P F β (n + 1)).app Z.obj.X₁ =
        (rightDerivedExactSourceMap S P F β n).app Z.obj.X₃ ≫
          ((CohomologicalDeltaFunctor.precompose S (precompShortExact S)
            F.rightDerivedDeltaFunctor).connecting n).app Z at hβ
      change (P.rightDerivedDeltaFunctor.connecting n).app Z ≫
          ((rightDerivedExactSourceMap S P F α (n + 1)).app Z.obj.X₁ +
            (rightDerivedExactSourceMap S P F β (n + 1)).app Z.obj.X₁) =
        ((rightDerivedExactSourceMap S P F α n).app Z.obj.X₃ +
          (rightDerivedExactSourceMap S P F β n).app Z.obj.X₃) ≫
            ((CohomologicalDeltaFunctor.precompose S (precompShortExact S)
              F.rightDerivedDeltaFunctor).connecting n).app Z
      rw [Preadditive.comp_add, Preadditive.add_comp, hα, hβ])

private theorem sumSourceRoute_eq (α β : P ⟶ S ⋙ F) :
    sumSourceRoute S P F α β = exactSourceDeltaMap S P F (α + β) := by
  apply exactSourceDeltaMap_unique S P F (α + β)
  change (rightDerivedExactSourceMap S P F α 0 + rightDerivedExactSourceMap S P F β 0) ≫
    (precompTargetZeroIso S F).hom = P.rightDerivedZeroIsoSelf.hom ≫ (α + β)
  rw [Preadditive.add_comp, rightDerivedExactSourceMap_zero_normalization,
    rightDerivedExactSourceMap_zero_normalization, Preadditive.comp_add]

/-- The actual comparison is additive in the original coefficient map. -/
theorem rightDerivedExactSourceMap_add (α β : P ⟶ S ⋙ F) (n : ℕ) :
    rightDerivedExactSourceMap S P F (α + β) n =
      rightDerivedExactSourceMap S P F α n + rightDerivedExactSourceMap S P F β n :=
  (congrArg (fun f => CohomologicalDeltaFunctor.Hom.app f n)
    (sumSourceRoute_eq S P F α β)).symm

private def identitySourceRoute : F.rightDerivedDeltaFunctor ⟶
    CohomologicalDeltaFunctor.precompose (𝟭 B) (precompShortExact (𝟭 B))
      F.rightDerivedDeltaFunctor :=
  CohomologicalDeltaFunctor.homMk B D (fun n => (Functor.leftUnitor (F.rightDerived n)).inv)
    (fun _ _ => by simp only [Functor.leftUnitor_inv_app, Category.comp_id, Category.id_comp])

private theorem identitySourceRoute_eq :
    identitySourceRoute F =
      exactSourceDeltaMap (𝟭 B) F F (Functor.leftUnitor F).inv := by
  apply exactSourceDeltaMap_unique (𝟭 B) F F (Functor.leftUnitor F).inv
  apply NatTrans.ext
  funext X
  change 𝟙 ((F.rightDerived 0).obj X) ≫ F.rightDerivedZeroIsoSelf.hom.app X =
    F.rightDerivedZeroIsoSelf.hom.app X ≫ 𝟙 (F.obj X)
  simp only [Category.id_comp, Category.comp_id]

/-- The identity source comparison is the inverse native left unitor. -/
theorem rightDerivedExactSourceMap_identity (n : ℕ) :
    rightDerivedExactSourceMap (𝟭 B) F F (Functor.leftUnitor F).inv n =
      (Functor.leftUnitor (F.rightDerived n)).inv :=
  (congrArg (fun f => CohomologicalDeltaFunctor.Hom.app f n)
    (identitySourceRoute_eq F)).symm

/-- The same specified reader is additive in its original source coefficient. -/
theorem cochainReaderExactSourceTransport_add
    {I : Type uI} (c : ComplexShape I) (i : I) (K : HomologicalComplex A c)
    (n : ℕ) (X : A)
    (r : ((P.mapHomologicalComplex c).obj K).homology i ⟶ (P.rightDerived n).obj X)
    (α β : P ⟶ S ⋙ F) :
    cochainReaderExactSourceTransport S P F (α + β) c i K n X r =
      cochainReaderExactSourceTransport S P F α c i K n X r +
        cochainReaderExactSourceTransport S P F β c i K n X r := by
  change r ≫ (rightDerivedExactSourceMap S P F (α + β) n).app X =
    (r ≫ (rightDerivedExactSourceMap S P F α n).app X) +
      (r ≫ (rightDerivedExactSourceMap S P F β n).app X)
  rw [rightDerivedExactSourceMap_add]
  exact Preadditive.comp_add _ _ _

/-- Identity source change retains the specified original cochain reader. -/
theorem cochainReaderExactSourceTransport_identity
    {I : Type uI} (c : ComplexShape I) (i : I) (K : HomologicalComplex A c)
    (n : ℕ) (X : A)
    (r : ((P.mapHomologicalComplex c).obj K).homology i ⟶ (P.rightDerived n).obj X) :
    cochainReaderExactSourceTransport (𝟭 A) P P (Functor.leftUnitor P).inv
      c i K n X r = r := by
  simp only [cochainReaderExactSourceTransport, rightDerivedExactSourceMap_identity,
    Functor.leftUnitor_inv_app, Category.comp_id]

end CategoryTheory.Functor.RightDerived
