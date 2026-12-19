/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRoosCoordinateNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDerivedLimOneNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassCoordinates

/-!
# Actual first-derived coordinates of an objectwise split Roos boundary

The published natural object isomorphism identifies the actual first right-derived
limit object with the Roos cokernel. Applying its inverse to the split-product
coordinate gives a morphism into the actual first-derived limit, natural in
original sequences and testing objects. Its cofree-resolution readout is retained.

This morphism is annihilated by the first-derived original inclusion. The published
linear obstruction-class equivalence therefore supplies a coordinate in the
original cokernel of the inverse-limit quotient map. This is an application of the
existing obstruction maps. No equality with a canonical native right-derived
connecting transformation is asserted or assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasExactLimitsOfShape (Discrete ℕᵒᵖ) C] [EnoughInjectives C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

/-- **The split-product boundary has coordinates in the actual first-derived limit.**
For objectwise split \(S\) and testing object \(U\), postcompose its positive
Roos coordinate with the inverse of the published natural \(R^1\lim\)-object chart.
This is linear over \(\operatorname{End}(U)^{\mathrm{op}}\). All displayed
exact-product, limit and injective-resolution contexts are retained.

Source: derived here. -/
def sequentialSplitRightDerivedCoordinate (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) (U : C) :
    (U ⟶ limit S.X₃) →ₗ[(End U)ᵐᵒᵖ]
      (U ⟶ ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj S.X₁) :=
  (((preadditiveCoyonedaObj U).map (sequentialRightDerivedOneIsoLimOne C S.X₁).inv).hom).comp
    (sequentialSplitBoundaryCoordinate S h U)

/-- **The actual first-derived chart reads the positive Roos boundary.** For
coherent \(x:U\to\lim S.X_3\), reading the constructed first-derived coordinate
through the natural chart gives the published positive Roos connecting map applied
to \(x\). The original short exactness is earned from the actual splitting data.

Source: derived here. -/
theorem sequentialSplitRightDerivedCoordinate_readout
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U x ≫
        (sequentialRightDerivedOneIsoLimOne C S.X₁).hom =
      x ≫ sequentialRoosConnecting S (sequentialShortExact_of_objectwiseSplitting S h) := by
  change (sequentialSplitBoundaryCoordinate S h U x ≫
    (sequentialRightDerivedOneIsoLimOne C S.X₁).inv) ≫
      (sequentialRightDerivedOneIsoLimOne C S.X₁).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    sequentialSplitBoundaryCoordinate_apply]

/-- **The first-derived coordinate retains its native cofree-resolution readout.**
For the actual split representative, the first-derived map is that representative
followed by the published second cofree-product inverse and its native derived
connecting map. This uses the actual object-comparison projection law; it imposes
no expected connecting-map equality. All displayed native contexts are retained.

Source: derived here. -/
theorem sequentialSplitRightDerivedCoordinate_cofree
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U x =
      sequentialSplitBoundaryRepresentative S h x ≫
        (sequentialCofreeSecondLimitProductIso C S.X₁).inv ≫
          sequentialCofreeDerivedConnecting C S.X₁ := by
  change (sequentialSplitBoundaryRepresentativeLinear S h U x ≫ sequentialLimOneπ S.X₁) ≫
    (sequentialRightDerivedOneIsoLimOne C S.X₁).inv = _
  rw [sequentialSplitBoundaryRepresentativeLinear_apply, Category.assoc,
    sequentialLimOneπ_comp_rightDerivedOneIso_inv]

/-- **Actual source and compatible coefficient maps preserve the first-derived coordinate.**
For \(\mu:S\to S'\), objectwise splitting choices, and coherent \(x\), the
constructed coordinate followed by \(R^1\lim(\mu_1)\) is the coordinate of
\(\lim(\mu_3)\circ x\). This is the published object-chart naturality together
with positive Roos naturality, under all displayed contexts.

Source: derived here. -/
theorem sequentialSplitRightDerivedCoordinate_naturality
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U x ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map μ.τ₁ =
      sequentialSplitRightDerivedCoordinate S' h' U (x ≫ limMap μ.τ₃) := by
  change (sequentialSplitBoundaryCoordinate S h U x ≫
      (sequentialRightDerivedOneIsoLimOne C S.X₁).inv) ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map μ.τ₁ =
    sequentialSplitBoundaryCoordinate S' h' U (x ≫ limMap μ.τ₃) ≫
      (sequentialRightDerivedOneIsoLimOne C S'.X₁).inv
  rw [Category.assoc, ← sequentialRightDerivedOneIsoLimOne_inv_naturality,
    ← Category.assoc, sequentialSplitBoundaryCoordinate_naturality]

/-- **Testing-object maps retain the actual first-derived coordinate.** For
\(u:V\to U\) and coherent \(x\), the coordinate of \(x\circ u\) is \(u\)
followed by the coordinate of \(x\). The object chart and all displayed native
contexts are unchanged.

Source: derived here. -/
theorem sequentialSplitRightDerivedCoordinate_precompose
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h V (u ≫ x) =
      u ≫ sequentialSplitRightDerivedCoordinate S h U x := by
  change sequentialSplitBoundaryCoordinate S h V (u ≫ x) ≫ _ =
    u ≫ (sequentialSplitBoundaryCoordinate S h U x ≫ _)
  rw [sequentialSplitBoundaryCoordinate_precompose, Category.assoc]

/-- **The actual first-derived coordinate is annihilated by the original inclusion.**
For coherent \(x\), its constructed map into \(R^1\lim(S.X_1)\) composes to zero
with \(R^1\lim(S.f)\). This follows from the positive Roos snake zero equation
and the actual natural object chart; all displayed native contexts are retained.

Source: derived here. -/
theorem sequentialSplitRightDerivedCoordinate_f_zero
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitRightDerivedCoordinate S h U x ≫
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map S.f = 0 := by
  change (sequentialSplitBoundaryCoordinate S h U x ≫
    (sequentialRightDerivedOneIsoLimOne C S.X₁).inv) ≫
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map S.f = 0
  rw [Category.assoc, ← sequentialRightDerivedOneIsoLimOne_inv_naturality,
    ← Category.assoc, sequentialSplitBoundaryCoordinate_apply, Category.assoc,
    sequentialRoosConnecting_limOneMap_f, comp_zero, zero_comp]

variable [HasDerivedCategory (ℕᵒᵖ ⥤ C)] [HasDerivedCategory C]
  [EnoughInjectives (ℕᵒᵖ ⥤ C)]
  [(lim (J := ℕᵒᵖ) (C := C)).Additive]
  [PreservesFiniteLimits (lim (J := ℕᵒᵖ) (C := C))]

/-- **The split coordinate is an actual native first-derived obstruction class.**
At each testing object \(U\), the constructed first-derived map lies in the
published annihilator module for the inverse-limit functor and original \(S\).
This is linear over \(\operatorname{End}(U)^{\mathrm{op}}\). The additional displayed
native derived-category, additivity and left-exact contexts are explicit.

Source: derived here. -/
def sequentialSplitRightDerivedKernelCoordinate
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S) (U : C) :
    (U ⟶ limit S.X₃) →ₗ[(End U)ᵐᵒᵖ]
      (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneKernelClasses S U where
  toFun x := ⟨sequentialSplitRightDerivedCoordinate S h U x,
    sequentialSplitRightDerivedCoordinate_f_zero S h U x⟩
  map_add' x y := by
    apply Subtype.ext
    exact (sequentialSplitRightDerivedCoordinate S h U).map_add x y
  map_smul' a x := by
    apply Subtype.ext
    exact (sequentialSplitRightDerivedCoordinate S h U).map_smul a x

/-- **The existing universal class inverse gives an original limit-cokernel coordinate.**
For coherent \(x:U\to\lim S.X_3\), apply the published native obstruction-class
linear inverse to its actual first-derived class. The result is a morphism
\(U\to\operatorname{coker}(\lim S.g)\), with no expected inverse or connecting
transformation as a premise. All displayed native contexts are retained.

Source: derived here. -/
def sequentialSplitNativeCokernelCoordinate
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S) (U : C) :
    (U ⟶ limit S.X₃) →ₗ[(End U)ᵐᵒᵖ]
      (U ⟶ cokernel (limMap S.g)) :=
  (((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
    (sequentialShortExact_of_objectwiseSplitting S h) U).symm.toLinearMap).comp
      (sequentialSplitRightDerivedKernelCoordinate S h U)

/-- **The original cokernel coordinate retains the actual first-derived map.**
Its composition with the published native obstruction inclusion is exactly the
constructed first-derived coordinate. This is the actual universal-class inverse
law, in all displayed native contexts; no sign or native connecting-map identity is imposed.

Source: derived here. -/
theorem sequentialSplitNativeCokernelCoordinate_inclusion
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitNativeCokernelCoordinate S h U x ≫
        (lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneObstructionInclusion S
          (sequentialShortExact_of_objectwiseSplitting S h) =
      sequentialSplitRightDerivedCoordinate S h U x := by
  exact congrArg Subtype.val
    (((lim (J := ℕᵒᵖ) (C := C)).rightDerivedOneClassLinearEquiv S
      (sequentialShortExact_of_objectwiseSplitting S h) U).apply_symm_apply
        (sequentialSplitRightDerivedKernelCoordinate S h U x))

end CategoryTheory.Limits
