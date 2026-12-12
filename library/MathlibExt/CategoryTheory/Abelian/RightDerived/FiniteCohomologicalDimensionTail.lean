/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.FunctorialInjectiveModel
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public meta import Lean.Elab.Tactic.Omega

/-!
# Upper-tail vanishing from ordinary coefficient cohomological dimension

A uniform ordinary right-derived bound `d` gives vanishing above `b+d` on
an object with cohomology at most `b`, using actual functorial injective
replacement data and the genuine universal derived unit. The object may
be unbounded below.

For `τ≤−1(A[2])`, the canonical truncation supplies the bound `b = −1`.
Thus an ordinary coefficient bound at most three gives vanishing in both
cohomological degrees three and four, while a bound at most four gives
vanishing in degree four. The coefficient bound remains an explicit
hypothesis; the shift and truncation do not imply it.
-/

@[expose] public section
noncomputable section

open CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive] (d : ℕ)
  (hF : FunctorFamily.VanishesAbove F.rightDerived d)
  (ρ : CochainComplex C ℤ ⥤ CochainComplex (InjectiveObject C) ℤ)
  (ι : 𝟭 (CochainComplex C ℤ) ⟶
    ρ ⋙ (Functor.mapHomologicalComplex (InjectiveObject.ι C) (ComplexShape.up ℤ)))
  (hι : ∀ K : CochainComplex C ℤ, QuasiIso (ι.app K))
  (RF : DerivedCategory C ⥤ DerivedCategory D)
  (ε : (Functor.mapHomologicalComplex F (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⟶
    DerivedCategory.Q ⋙ RF)
  [RF.IsRightDerivedFunctor ε (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]

include d hF ρ ι hι ε in
/-- Uniform ordinary coefficient cohomological dimension at most `d` makes
`H^q(RF K)` zero whenever `K` has cohomology at most `b` and `b+d < q`.
Actual functorial injective replacements and the universal derived unit
are used; no lower cohomological bound on `K` is required. -/
theorem isZero_homology_rightDerived_above_upper_bound
    (K : DerivedCategory C) (b q : ℤ) (hK : K.IsLE b) (hq : b + (d : ℤ) < q) :
    IsZero ((DerivedCategory.homologyFunctor D q).obj (RF.obj K)) := by
  letI : (RF.obj K).IsLE (b + (d : ℤ)) :=
    F.isLE_rightDerived_of_functorialInjectiveResolutions d hF ρ ι hι RF ε K b hK
  exact DerivedCategory.isZero_of_isLE (RF.obj K) (b + (d : ℤ)) q hq

include d hF ρ ι hι ε in
/-- A uniform ordinary coefficient bound `d ≤ 3` makes both `H³` and `H⁴`
of `RF(τ≤−1(A[2]))` zero. The source `A` is arbitrary in the unbounded
derived category, and the truncation supplies its upper bound. -/
theorem isZero_homology_three_and_four_rightDerived_truncLE_shift_two
    (A : DerivedCategory C) (hd : d ≤ 3) :
    IsZero ((DerivedCategory.homologyFunctor D 3).obj
      (RF.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) ∧
    IsZero ((DerivedCategory.homologyFunctor D 4).obj
      (RF.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) := by
  let K := (DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)
  have hK : K.IsLE (-1) := inferInstance
  constructor
  · exact F.isZero_homology_rightDerived_above_upper_bound d hF ρ ι hι RF ε
      K (-1) 3 hK (by omega)
  · exact F.isZero_homology_rightDerived_above_upper_bound d hF ρ ι hι RF ε
      K (-1) 4 hK (by omega)

include d hF ρ ι hι ε in
/-- A uniform ordinary coefficient bound `d ≤ 4` makes
`H⁴(RF(τ≤−1(A[2])))` zero. This bound places degree three at the possible
upper endpoint and supplies no degree-three vanishing claim. -/
theorem isZero_homology_four_rightDerived_truncLE_shift_two
    (A : DerivedCategory C) (hd : d ≤ 4) :
    IsZero ((DerivedCategory.homologyFunctor D 4).obj
      (RF.obj ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) := by
  let K := (DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)
  have hK : K.IsLE (-1) := inferInstance
  exact F.isZero_homology_rightDerived_above_upper_bound d hF ρ ι hι RF ε
    K (-1) 4 hK (by omega)

end CategoryTheory.Functor
