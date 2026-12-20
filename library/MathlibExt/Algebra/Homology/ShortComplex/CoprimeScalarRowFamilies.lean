/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarNaturality
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Arbitrary diagram families of coprime exact splittings

Computed sections and retractions of pointwise actual exact rows assemble into
natural transformations over every indexing category. The native functor-category
short-complex equivalence then gives a splitting of the whole original diagram
row. No finite indexing, colimit preservation, or global exactness premise is
needed for this constructed family splitting.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v w w'

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {J : Type w} [Category.{w'} J]
variable (F : J ⥤ ShortComplex C) (hF : ∀ j, (F.obj j).ShortExact)
variable (n m a b : ℤ)
variable (hn : ∀ j, n • 𝟙 (F.obj j).X₁ = 0) (hm : ∀ j, m • 𝟙 (F.obj j).X₃ = 0)

include hF hn hm in
/-- Computed original sections assemble into a natural transformation of diagrams. -/
def coprimeScalarSectionNatTrans (hbez : a * n + b * m = 1) : F ⋙ π₃ ⟶ F ⋙ π₂ where
  app j := (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).s
  naturality {j k} f :=
    coprimeScalarSplitting_s_naturality (hF j) (hF k) (F.map f) n m a b
      (hn j) (hn k) (hm j) (hm k) hbez

include hF hn hm in
/-- Computed original retractions assemble into a natural transformation of diagrams. -/
def coprimeScalarRetractionNatTrans (hbez : a * n + b * m = 1) : F ⋙ π₂ ⟶ F ⋙ π₁ where
  app j := (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).r
  naturality {j k} f :=
    coprimeScalarSplitting_r_naturality (hF j) (hF k) (F.map f) n m a b
      (hn j) (hn k) (hm j) (hm k) hbez

/-- Every section component is the original pointwise computed section. -/
@[simp] theorem coprimeScalarSectionNatTrans_app (hbez : a * n + b * m = 1) (j : J) :
    (coprimeScalarSectionNatTrans F hF n m a b hn hm hbez).app j =
      (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).s := rfl

/-- Every retraction component is the original pointwise computed retraction. -/
@[simp] theorem coprimeScalarRetractionNatTrans_app (hbez : a * n + b * m = 1) (j : J) :
    (coprimeScalarRetractionNatTrans F hF n m a b hn hm hbez).app j =
      (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).r := rfl

include hF hn hm in
/-- Native functor-category assembly gives a splitting of the whole original diagram row. -/
def coprimeScalarFamilySplitting (hbez : a * n + b * m = 1) :
    ((functorEquivalence J C).inverse.obj F).Splitting where
  r := coprimeScalarRetractionNatTrans F hF n m a b hn hm hbez
  s := coprimeScalarSectionNatTrans F hF n m a b hn hm hbez
  f_r := by
    apply NatTrans.ext
    funext j
    exact (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).f_r
  s_g := by
    apply NatTrans.ext
    funext j
    exact (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).s_g
  id := by
    apply NatTrans.ext
    funext j
    exact (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).id

include hF hn hm in
/-- The whole native diagram row is short exact because its splitting is constructed. -/
theorem coprimeScalarFamilyRow_shortExact (hbez : a * n + b * m = 1) :
    ((functorEquivalence J C).inverse.obj F).ShortExact :=
  (coprimeScalarFamilySplitting F hF n m a b hn hm hbez).shortExact

/-- The whole-family section retains its original pointwise computed section. -/
theorem coprimeScalarFamilySplitting_s_app (hbez : a * n + b * m = 1) (j : J) :
    (coprimeScalarFamilySplitting F hF n m a b hn hm hbez).s.app j =
      (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).s := rfl

/-- The whole-family retraction retains its original pointwise computed retraction. -/
theorem coprimeScalarFamilySplitting_r_app (hbez : a * n + b * m = 1) (j : J) :
    (coprimeScalarFamilySplitting F hF n m a b hn hm hbez).r.app j =
      (coprimeScalarSplitting (F.obj j) (hF j) n m a b (hn j) (hm j) hbez).r := rfl

end CategoryTheory.ShortComplex
