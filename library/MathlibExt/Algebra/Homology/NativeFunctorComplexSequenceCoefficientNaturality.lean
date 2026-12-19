/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexCoefficientSequenceRows
public import Mathlib.CategoryTheory.Whiskering

/-!
# Original sequence coefficient and source naturality

The original assembled sequence uses the native coefficient natural
transformation on mapped homological complexes. Degree and diagram
components give the actual original coefficient components. Native
sequence maps retain the original source square, while composition
is inherited from the actual mapped natural transformations rather
than from a separate comparison factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  {H K L : D ⥤ E} [H.Additive] [K.Additive] [L.Additive]

local notation "R" F => (Functor.whiskeringRight J D E).obj F
local notation "A" S => S.map functorToComplexOfFunctors
local notation "T" a =>
  NatTrans.mapHomologicalComplex ((Functor.whiskeringRight J D E).map a) c

/-- The actual native coefficient map on the original assembled short complex. -/
abbrev ofFunctorShortComplexCoefficient
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K) :
    (A S).map ((R H).mapHomologicalComplex c) ⟶
      (A S).map ((R K).mapHomologicalComplex c) :=
  (A S).mapNatTrans (T a)

/-- The original first sequence object retains the actual coefficient component. -/
theorem ofFunctorShortComplexCoefficient_τ₁
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K) (i : ι) (j : J) :
    ((ofFunctorShortComplexCoefficient S a).τ₁.f i).app j =
      a.app ((S.X₁.obj j).X i) := rfl

/-- The original middle sequence object retains the actual coefficient component. -/
theorem ofFunctorShortComplexCoefficient_τ₂
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K) (i : ι) (j : J) :
    ((ofFunctorShortComplexCoefficient S a).τ₂.f i).app j =
      a.app ((S.X₂.obj j).X i) := rfl

/-- The original last sequence object retains the actual coefficient component. -/
theorem ofFunctorShortComplexCoefficient_τ₃
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K) (i : ι) (j : J) :
    ((ofFunctorShortComplexCoefficient S a).τ₃.f i).app j =
      a.app ((S.X₃.obj j).X i) := rfl

/-- Original first-map commutativity is the actual coefficient naturality square. -/
theorem ofFunctorShortComplexCoefficient_f
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K) (i : ι) (j : J) :
    H.map ((S.f.app j).f i) ≫ a.app ((S.X₂.obj j).X i) =
      a.app ((S.X₁.obj j).X i) ≫ K.map ((S.f.app j).f i) :=
  a.naturality ((S.f.app j).f i)

/-- Original last-map commutativity is the actual coefficient naturality square. -/
theorem ofFunctorShortComplexCoefficient_g
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K) (i : ι) (j : J) :
    H.map ((S.g.app j).f i) ≫ a.app ((S.X₃.obj j).X i) =
      a.app ((S.X₂.obj j).X i) ≫ K.map ((S.g.app j).f i) :=
  a.naturality ((S.g.app j).f i)

/-- Original source row maps retain the actual assembled coefficient square. -/
theorem ofFunctorShortComplexCoefficient_source
    {S U : ShortComplex (J ⥤ HomologicalComplex D c)} (f : S ⟶ U) (a : H ⟶ K) :
    ((R H).mapHomologicalComplex c).mapShortComplex.map
        (functorToComplexOfFunctors.mapShortComplex.map f) ≫
      ofFunctorShortComplexCoefficient U a =
    ofFunctorShortComplexCoefficient S a ≫
      ((R K).mapHomologicalComplex c).mapShortComplex.map
        (functorToComplexOfFunctors.mapShortComplex.map f) := by
  apply CategoryTheory.ShortComplex.Hom.ext
  · exact (T a).naturality (functorToComplexOfFunctors.map f.τ₁)
  · exact (T a).naturality (functorToComplexOfFunctors.map f.τ₂)
  · exact (T a).naturality (functorToComplexOfFunctors.map f.τ₃)

/-- Original sequence coefficient composition uses native mapped transformation composition. -/
theorem ofFunctorShortComplexCoefficient_comp
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (a : H ⟶ K) (b : K ⟶ L) :
    ofFunctorShortComplexCoefficient S (a ≫ b) =
      ofFunctorShortComplexCoefficient S a ≫ ofFunctorShortComplexCoefficient S b := by
  apply CategoryTheory.ShortComplex.Hom.ext
  · apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    rfl
  · apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    rfl
  · apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    rfl

end HomologicalComplex
