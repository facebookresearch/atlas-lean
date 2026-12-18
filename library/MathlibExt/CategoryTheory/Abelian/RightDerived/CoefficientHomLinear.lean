/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientAdditivity
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientHomProbes
public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveHomDetection
public import MathlibExt.CategoryTheory.Abelian.RightDerived.AdditiveComparison
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Native derived coefficients as integer-linear Hom operators

The already proved additive homomorphism on coefficient transformations is
an integer-linear map on the native natural-transformation hom groups. Its
composition with actual component evaluation and native precomposition gives
Hom probes in each derived degree. This construction uses coefficient-map
additivity, not additivity of a derived functor on source-object morphisms.

Finite-projective Hom detection applies to the actual derived functors.
No right-derived comparison outcome or noncommutative scalar-linearity class
is assumed; all original source and target universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE uR vM

namespace MathlibExt.DerivedCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {F G H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]

/-- **The native derived coefficient assignment is integer-linear.**
The map \(\alpha\mapsto R^n\alpha\) is a linear map over
\(\mathbb Z\) between the existing natural-transformation hom groups.

**Context.** The categories are abelian, \(C\) has injective resolutions,
and \(F,G\) are additive. The coefficient additive homomorphism is already
proved by actual native injective comparisons; its integer law is reused.

Source: derived here. -/
def nativeRightDerivedLinearMap (F G : C ⥤ E) [F.Additive] [G.Additive] (n : ℕ) :
    (F ⟶ G) →ₗ[ℤ] (F.rightDerived n ⟶ G.rightDerived n) :=
  (nativeRightDerivedAddMonoidHom F G n).toIntLinearMap

/-- **The derived linear map is the original native assignment.**
For \(\alpha:F\Rightarrow G\), its value is exactly \(R^n\alpha\)
with no change to the two native derived functors or coefficient map.

Source: derived here. -/
@[simp] theorem nativeRightDerivedLinearMap_apply (n : ℕ) (α : F ⟶ G) :
    nativeRightDerivedLinearMap F G n α = NatTrans.rightDerived α n := rfl

/-- **The actual derived assignment preserves integer scalar coefficients.**
For \(a\in\mathbb Z\), one has \(R^n(a\alpha)=aR^n\alpha\).

**Context.** Only the canonical integer action on native hom groups is
used; no \(R\)-linear functor class over a noncommutative ring is imposed.

Source: derived here. -/
theorem nativeRightDerived_integer (n : ℕ) (a : ℤ) (α : F ⟶ G) :
    NatTrans.rightDerived (a • α) n = a • NatTrans.rightDerived α n := by
  exact (nativeRightDerivedLinearMap F G n).map_smul a α

/-- **The actual derived assignment preserves coefficient subtraction.**
The relation is \(R^n(\alpha-\beta)=R^n\alpha-R^n\beta\).

**Context.** \(\alpha,\beta\) have the same additive source and target
functors; the hom-group subtraction is the native preadditive subtraction.

Source: derived here. -/
theorem nativeRightDerived_sub (n : ℕ) (α β : F ⟶ G) :
    NatTrans.rightDerived (α - β) n =
      NatTrans.rightDerived α n - NatTrans.rightDerived β n := by
  exact (nativeRightDerivedLinearMap F G n).map_sub α β

/-- **A native derived Hom probe is linear in its original coefficient.**
For \(f:U\to R^nF(X)\), this map sends \(\alpha\) to
\(f\gg(R^n\alpha)_X\).

**Context.** \(U\) is an arbitrary object of the abelian target, and
\(X\) is any source object; neither is required to be flat or projective.

Source: derived here. -/
def nativeRightDerivedSourceProbe (n : ℕ) (X : C) (U : E)
    (f : U ⟶ (F.rightDerived n).obj X) : (F ⟶ G) →ₗ[ℤ]
      (U ⟶ (G.rightDerived n).obj X) :=
  (CoefficientHom.sourceProbeLinear X U f).comp (nativeRightDerivedLinearMap F G n)

/-- **The derived source probe retains the actual component.**
The value at \(\alpha\) is \(f\gg(R^n\alpha)_X\), with the same
native derived functors, source object, and test map.

Source: derived here. -/
@[simp] theorem nativeRightDerivedSourceProbe_apply (n : ℕ) (X : C) (U : E)
    (f : U ⟶ (F.rightDerived n).obj X) (α : F ⟶ G) :
    nativeRightDerivedSourceProbe n X U f α = f ≫ (NatTrans.rightDerived α n).app X := rfl

/-- **Native derived source probes preserve integer linear combinations.**
For \(a,b\in\mathbb Z\), the equation is
\(P_f(R^n(a\alpha+b\beta))=aP_f(R^n\alpha)+bP_f(R^n\beta)\).

**Context.** The target is abelian and \(f\) is an arbitrary map into
the actual derived source object; no detecting-object assumption is used.

Source: derived here. -/
theorem nativeRightDerivedSourceProbe_linear_combination (n : ℕ) (X : C)
    (U : E) (f : U ⟶ (F.rightDerived n).obj X) (a b : ℤ) (α β : F ⟶ G) :
    nativeRightDerivedSourceProbe n X U f (a • α + b • β) =
      a • nativeRightDerivedSourceProbe n X U f α +
        b • nativeRightDerivedSourceProbe n X U f β := by
  rw [map_add, map_smul, map_smul]

/-- **Native derived Hom probes keep coefficient composition order.**
For \(\alpha:F\Rightarrow G\), \(\beta:G\Rightarrow H\), the equation
is \(P_f(R^n(\alpha\beta))=P_f(R^n\alpha)\gg(R^n\beta)_X\).

**Context.** All three original functors are additive. The native
coefficient-composition theorem, rather than a comparison factory, is used.

Source: derived here. -/
theorem nativeRightDerivedSourceProbe_comp (n : ℕ) (X : C) (U : E)
    (f : U ⟶ (F.rightDerived n).obj X) (α : F ⟶ G) (β : G ⟶ H) :
    nativeRightDerivedSourceProbe n X U f (α ≫ β) =
      nativeRightDerivedSourceProbe n X U f α ≫ (NatTrans.rightDerived β n).app X := by
  change f ≫ (NatTrans.rightDerived (α ≫ β) n).app X =
    (f ≫ (NatTrans.rightDerived α n).app X) ≫ (NatTrans.rightDerived β n).app X
  rw [NatTrans.rightDerived_comp]
  exact (Category.assoc _ _ _).symm

end MathlibExt.DerivedCoefficient

namespace MathlibExt.CoefficientHom

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {F G : ModuleCat.{vM} R ⥤ E} [F.Additive] [G.Additive]

/-- **A derived generator zero kills all finite-projective Hom probes.**
If \((R^n\alpha)_{\operatorname{Shrink}R}=0\), then
\(f\gg(R^n\alpha)_M=0\) for every finite projective \(M\).

**Context.** \(R\) is an arbitrary small ring, the native injective
resolutions are retained, and \(f:U\to R^nF(M)\) is unrestricted.

Source: derived here. -/
theorem nativeRightDerived_source_probes_zero_iff (α : F ⟶ G) (n : ℕ) :
    (∀ (M : ModuleCat.{vM} R), Module.Finite R M → Module.Projective R M →
      ∀ (U : E) (f : U ⟶ (F.rightDerived n).obj M),
        DerivedCoefficient.nativeRightDerivedSourceProbe n M U f α = 0) ↔
      (NatTrans.rightDerived α n).app (ModuleCat.of R (Shrink.{vM} R)) = 0 := by
  exact finite_projective_source_probes_zero_iff (NatTrans.rightDerived α n)

end MathlibExt.CoefficientHom
