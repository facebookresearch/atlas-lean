/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCoherentLiftNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRightDerivedCoordinates

/-!
# Projective test objects and exact sequential-limit lifting

For an actual objectwise split tower sequence and \(x:U\to\lim S_3\),
a coherent middle lift kills the positive Roos coordinate. When \(U\) is
projective, zero coordinate supplies an actual difference primitive through
the native exact cokernel sequence, hence an actual coherent lift.

This identifies the kernel of the linear coordinate map with the range of
postcomposition by \(\lim(g)\). The existing natural object chart gives the
same criterion for the actual first right-derived coordinate.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **A coherent lift kills the positive boundary coordinate.** For any
\(U\), actual sequence \(S,h\), and lift \(y\lim(g)=x\), the coordinate
of \(x\) is zero. The existing positive limit-connecting composite vanishes.

Source: derived here. -/
theorem sequentialBoundaryCoordinate_zero_of_lift
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U : C} (x : U ⟶ limit S.X₃) (y : SequentialCoherentLift S x) :
    sequentialSplitBoundaryCoordinate S h U x = 0 := by
  rw [sequentialSplitBoundaryCoordinate_apply, ← y.property, Category.assoc,
    sequentialLimitMap_g_connecting, comp_zero]

/-- **Projectivity supplies an actual boundary primitive.** For a
projective test object \(U\), zero positive coordinate on
\(x:U\to\lim S_3\) gives a map \(a:U\to P_{S_1}\) with
\(a d_{S_1}=r_h(x)\). The native exact cokernel sequence supplies the lift.

Source: derived here. -/
def sequentialProjectiveBoundaryPrimitive (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} [Projective U]
    (x : U ⟶ limit S.X₃) (hx : sequentialSplitBoundaryCoordinate S h U x = 0) :
    SequentialBoundaryPrimitive S h x := by
  have hz : sequentialSplitBoundaryRepresentative S h x ≫ sequentialLimOneπ S.X₁ = 0 := by
    rw [← sequentialSplitBoundaryRepresentative_connecting,
      ← sequentialSplitBoundaryCoordinate_apply]
    exact hx
  let a := (sequentialDifference_limOne_exact S.X₁).liftFromProjective
    (sequentialSplitBoundaryRepresentative S h x) hz
  exact ⟨a, (sequentialDifference_limOne_exact S.X₁).liftFromProjective_comp
    (sequentialSplitBoundaryRepresentative S h x) hz⟩

/-- **Projective zero-coordinate coherent lift.** Under the preceding
hypotheses, correct the chosen product lift by the native projective
primitive. The result is an actual \(y:U\to\lim S_2\) with \(y\lim(g)=x\).

Source: derived here. -/
def sequentialProjectiveCoherentLift (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} [Projective U]
    (x : U ⟶ limit S.X₃) (hx : sequentialSplitBoundaryCoordinate S h U x = 0) :
    SequentialCoherentLift S x :=
  sequentialPrimitiveToLift S h x (sequentialProjectiveBoundaryPrimitive S h x hx)

/-- **Exact lifting criterion for a projective test object.** For actual
\(S,h\) and projective \(U\), the positive coordinate of
\(x:U\to\lim S_3\) vanishes exactly when \(x\) has a coherent middle-limit
lift. Projectivity permits lifting through the difference cokernel.

Source: derived here. -/
theorem sequentialBoundaryCoordinate_zero_iff_exists_lift
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U : C} [Projective U] (x : U ⟶ limit S.X₃) :
    sequentialSplitBoundaryCoordinate S h U x = 0 ↔
      ∃ y : U ⟶ limit S.X₂, y ≫ limMap S.g = x := by
  constructor
  · intro hx
    exact ⟨(sequentialProjectiveCoherentLift S h x hx).val,
      (sequentialProjectiveCoherentLift S h x hx).property⟩
  · rintro ⟨y, hy⟩
    exact sequentialBoundaryCoordinate_zero_of_lift S h x ⟨y, hy⟩

/-- **Linear exactness on projective test objects.** For actual \(S,h\)
and projective \(U\), the range of
\(\operatorname{Hom}(U,\lim S_2)\to\operatorname{Hom}(U,\lim S_3)\)
is the kernel of the positive boundary-coordinate linear map, over
\(\operatorname{End}(U)^{op}\).

Source: derived here. -/
theorem sequentialProjectiveBoundary_range_eq_kernel
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) [Projective U] :
    LinearMap.range (((preadditiveCoyonedaObj U).map (limMap S.g)).hom) =
      LinearMap.ker (sequentialSplitBoundaryCoordinate S h U) := by
  apply Submodule.ext
  intro x
  change (∃ y : U ⟶ limit S.X₂, y ≫ limMap S.g = x) ↔
    sequentialSplitBoundaryCoordinate S h U x = 0
  exact (sequentialBoundaryCoordinate_zero_iff_exists_lift S h x).symm

section RightDerived

variable [HasExactLimitsOfShape (Discrete ℕᵒᵖ) C] [EnoughInjectives C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

/-- **The actual right-derived coordinate has the same zero condition.**
For \(S,h,U,x\) as above and the stated exact-product and injective-resolution
hypotheses, the existing natural chart
\(R^1\lim(S_1)\cong\operatorname{lim}^1(S_1)\) identifies the zero conditions
of the transported right-derived coordinate and the positive Roos coordinate.

Source: derived here. -/
theorem sequentialRightDerivedCoordinate_zero_iff_boundary
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U : C} (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U x = 0 ↔
      sequentialSplitBoundaryCoordinate S h U x = 0 := by
  constructor
  · intro hx
    have hzero : sequentialSplitRightDerivedCoordinate S h U x ≫
        (sequentialRightDerivedOneIsoLimOne C S.X₁).hom = 0 := by rw [hx, zero_comp]
    rw [sequentialSplitRightDerivedCoordinate_readout,
      ← sequentialSplitBoundaryCoordinate_apply] at hzero
    exact hzero
  · intro hx
    apply (cancel_mono (sequentialRightDerivedOneIsoLimOne C S.X₁).hom).mp
    rw [sequentialSplitRightDerivedCoordinate_readout, zero_comp,
      ← sequentialSplitBoundaryCoordinate_apply]
    exact hx

/-- **Actual first-derived lifting criterion.** With the same resolution
hypotheses and projective \(U\), the actual transported coordinate in
\(R^1\lim(S_1)\) is zero exactly when \(x:U\to\lim S_3\) has a coherent
middle-limit lift. The original right-derived object is retained.

Source: derived here. -/
theorem sequentialRightDerivedCoordinate_zero_iff_exists_lift
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U : C} [Projective U] (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U x = 0 ↔
      ∃ y : U ⟶ limit S.X₂, y ≫ limMap S.g = x :=
  (sequentialRightDerivedCoordinate_zero_iff_boundary S h x).trans
    (sequentialBoundaryCoordinate_zero_iff_exists_lift S h x)

/-- **First-derived Hom exactness.** Under the same hypotheses and
projective \(U\), the range of postcomposition by \(\lim(g)\) is the kernel
of the actual \(R^1\lim\)-coordinate linear map. The coefficient ring is
\(\operatorname{End}(U)^{op}\).

Source: derived here. -/
theorem sequentialProjectiveRightDerived_range_eq_kernel
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) [Projective U] :
    LinearMap.range (((preadditiveCoyonedaObj U).map (limMap S.g)).hom) =
      LinearMap.ker (sequentialSplitRightDerivedCoordinate S h U) := by
  apply Submodule.ext
  intro x
  change (∃ y : U ⟶ limit S.X₂, y ≫ limMap S.g = x) ↔
    sequentialSplitRightDerivedCoordinate S h U x = 0
  exact (sequentialRightDerivedCoordinate_zero_iff_exists_lift S h x).symm

end RightDerived

end CategoryTheory.Limits
