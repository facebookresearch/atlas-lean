/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplex.ComponentSplitting
public import MathlibExt.Algebra.Homology.TotalComplex.HasTotalOfCoproducts
public import Mathlib.Algebra.Homology.Additive

/-! The total of the binary biproduct short complex of two bicomplexes is short exact. -/

-- The example and its fixtures are local to this test module.
set_option linter.privateModule false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂.ComponentSplittingTest

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I₁ I₂ : Type} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

private def splitPair (K L : HomologicalComplex₂ C c₁ c₂) :
    ShortComplex (HomologicalComplex₂ C c₁ c₂) :=
  ShortComplex.mk (biprod.inl : K ⟶ K ⊞ L) (biprod.snd : K ⊞ L ⟶ L) (by simp)

private theorem componentZero (K L : HomologicalComplex₂ C c₁ c₂) (p : I₁) (q : I₂) :
    ((splitPair K L).f.f p).f q ≫ ((splitPair K L).g.f p).f q = 0 :=
  congrArg (fun f => (f.f p).f q) (splitPair K L).zero

private def componentSplit (K L : HomologicalComplex₂ C c₁ c₂) (p : I₁) (q : I₂) :
    (ShortComplex.mk
      (((splitPair K L).f.f p).f q)
      (((splitPair K L).g.f p).f q)
      (componentZero K L p q)).Splitting := by
  let F : HomologicalComplex₂ C c₁ c₂ ⥤ C :=
    HomologicalComplex.eval (HomologicalComplex C c₂) c₁ p ⋙
      HomologicalComplex.eval C c₂ q
  letI : F.Additive := by
    dsimp only [F]
    infer_instance
  change ((splitPair K L).map F).Splitting
  exact (ShortComplex.Splitting.ofHasBinaryBiproduct K L).map F

variable [HasCoproducts.{0} C]
variable {I₁₂ : Type} (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ c₂ c₁₂]

local instance (K : HomologicalComplex₂ C c₁ c₂) : K.HasTotal c₁₂ := by
  classical
  exact hasTotal_of_hasCoproducts c₁₂ K

variable [DecidableEq I₁₂]

example (K L : HomologicalComplex₂ C c₁ c₂) :
    (componentwiseTotalShortComplex c₁₂ (splitPair K L).f (splitPair K L).g
      (componentZero K L)).ShortExact :=
  componentwiseTotalShortComplex_shortExact c₁₂ (splitPair K L).f (splitPair K L).g
    (componentZero K L) (componentSplit K L)

end HomologicalComplex₂.ComponentSplittingTest
