/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.AdditiveComparison
public import Mathlib.Algebra.Homology.Additive

/-!
# The actual native derived coefficient assignment as an additive homomorphism

The native assignment α ↦ NatTrans.rightDerived α n preserves addition by
its actual injective-resolution component formula. This yields an additive
homomorphism on the existing natural-transformation hom groups. Its zero,
natural-scalar and integer-scalar laws are the ordinary group-homomorphism
laws, without a new derived factory or an assumed additive outcome.

This is additivity in coefficient transformations F ⟶ G. It is distinct from
additivity of a fixed derived functor on source-object morphisms. The source
functors are additive and the categories abelian; exactness and scalar
linearity over a noncommutative ring are not assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace MathlibExt.DerivedCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual derived coefficient components preserve addition.** For
\(α,β:F\Rightarrow G\), the identity is
\((R^n(α+β))_X=(R^nα)_X+(R^nβ)_X\).

**Hypotheses.** The functors are additive, the categories are abelian, and
\(C\) has injective resolutions. The actual cochain maps on one resolution
are added, then passed through native homology and its two comparison charts.
No desired additive-result hypothesis or derived-functor map-add inference
replaces this coefficient-map calculation.

Source: derived here. -/
private theorem nativeRightDerived_add_app
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α β : F ⟶ G) (X : C) (n : ℕ) :
    (NatTrans.rightDerived (α + β) n).app X =
      (NatTrans.rightDerived α n).app X + (NatTrans.rightDerived β n).app X := by
  let I : InjectiveResolution X := injectiveResolution X
  have hchain : (NatTrans.mapHomologicalComplex (α + β) (ComplexShape.up ℕ)).app
      I.cocomplex = (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex +
        (NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app I.cocomplex := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  rw [InjectiveResolution.rightDerived_app_eq (α + β) I n,
    InjectiveResolution.rightDerived_app_eq α I n,
    InjectiveResolution.rightDerived_app_eq β I n, hchain,
    Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- **The unchanged native coefficient assignment is an additive homomorphism.**
The actual map is \(α\mapsto R^nα\) from \(F\to G\) natural transformations
to \(R^nF\to R^nG\) natural transformations.

**Hypotheses.** \(F,G\) are additive, \(C,D\) are abelian, and \(C\) has
injective resolutions. Component additivity is proved by the native comparison;
zero follows by cancellation in the actual target hom group. No exactness,
expected comparison factory, or assumed coefficient-additivity premise occurs.

Source: derived here. -/
def nativeRightDerivedAddMonoidHom
    (F G : C ⥤ D) [F.Additive] [G.Additive] (n : ℕ) :
    (F ⟶ G) →+ (F.rightDerived n ⟶ G.rightDerived n) := by
  have hA : ∀ α β : F ⟶ G, NatTrans.rightDerived (α + β) n =
      NatTrans.rightDerived α n + NatTrans.rightDerived β n := by
    intro α β
    apply NatTrans.ext'
    funext X
    exact nativeRightDerived_add_app α β X n
  have h0 : NatTrans.rightDerived (0 : F ⟶ G) n = 0 := by
    have hh : NatTrans.rightDerived (0 : F ⟶ G) n +
        NatTrans.rightDerived (0 : F ⟶ G) n =
      NatTrans.rightDerived (0 : F ⟶ G) n + 0 := by
      simpa only [zero_add, add_zero] using (hA 0 0).symm
    exact add_left_cancel hh
  exact { toFun := fun α => NatTrans.rightDerived α n, map_zero' := h0, map_add' := hA }

/-- **The additive homomorphism retains the native coefficient map.**
Its value at \(α\) is exactly \(R^nα\), with the original native functors.

**Hypotheses.** The same additive functors and injective-resolution context
are retained. This is a definitional reader for the constructed homomorphism,
not a replacement-derived-functor comparison.

Source: derived here. -/
@[simp]
theorem nativeRightDerivedAddMonoidHom_apply
    (F G : C ⥤ D) [F.Additive] [G.Additive] (n : ℕ) (α : F ⟶ G) :
    nativeRightDerivedAddMonoidHom F G n α = NatTrans.rightDerived α n := rfl

end MathlibExt.DerivedCoefficient
