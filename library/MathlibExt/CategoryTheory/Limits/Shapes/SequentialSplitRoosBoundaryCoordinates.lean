/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialObjectwiseSplitProducts
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSixTermNaturality
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Original split-product coordinates of the positive Roos boundary

For an objectwise split short complex of inverse systems, an actual coherent
quotient element first lifts through the product section. Applying the original
Roos difference and the product retraction gives a morphism into the first product.
Its canonical cokernel class is the published positive Roos connecting map.

The representative depends on the chosen component splittings. Its cokernel
class does not. Both the representative and its class are linear over the opposite
endomorphism ring of an arbitrary testing object. The exact-product and limit
hypotheses of the published snake provider remain explicit.

This identifies coordinates of the positive Roos boundary. It makes no identification
with a canonical native right-derived connecting transformation.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **The original coherent quotient morphism has an actual product lift.**
For objectwise splitting \(h\) of \(S\) and \(x:T\to\lim S.X_3\), compose its
native limit-to-product map with the given product section. This gives
\(T\to\prod S.X_2\), in the displayed abelian, product-exact and limit contexts.

Source: derived here. -/
def sequentialSplitBoundaryLift (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {T : C} (x : T ⟶ limit S.X₃) :
    T ⟶ sequentialProduct S.X₂ :=
  (x ≫ sequentialLimitToProduct S.X₃) ≫ sequentialSplitProductSection S h

/-- **The product lift retains the original coherent quotient.** Applying the
original product quotient to the constructed lift gives exactly the native
limit-to-product image of \(x\). No naturality of the component splittings is assumed.
All displayed native provider contexts are retained.

Source: derived here. -/
theorem sequentialSplitBoundaryLift_g (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {T : C} (x : T ⟶ limit S.X₃) :
    sequentialSplitBoundaryLift S h x ≫ sequentialProductMap S.g =
      x ≫ sequentialLimitToProduct S.X₃ := by
  change ((x ≫ sequentialLimitToProduct S.X₃) ≫ sequentialSplitProductSection S h) ≫
    sequentialProductMap S.g = x ≫ sequentialLimitToProduct S.X₃
  rw [Category.assoc, sequentialSplitProductSection_g, Category.comp_id]

/-- **The original difference of the lifted quotient has zero product quotient.**
For actual coherent \(x\), the product lift followed by the Roos difference
lands in the kernel of the product quotient. The proof uses original tower
naturality and the native zero difference of a coherent limit element.
The displayed exact-product and limit contexts are retained.

Source: derived here. -/
theorem sequentialSplitBoundaryLift_difference_g (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {T : C} (x : T ⟶ limit S.X₃) :
    (sequentialSplitBoundaryLift S h x ≫ sequentialDifference S.X₂) ≫
      sequentialProductMap S.g = 0 := by
  rw [Category.assoc, ← sequentialDifference_naturality, ← Category.assoc,
    sequentialSplitBoundaryLift_g, Category.assoc,
    sequentialLimitToProduct_comp_difference, comp_zero]

/-- **The split-product representative is an actual first-product morphism.**
For coherent \(x:T\to\lim S.X_3\), apply the original difference to its product
lift, then the actual product retraction. This gives \(T\to\prod S.X_1\).
The native source and all displayed product/limit contexts are retained.

Source: derived here. -/
def sequentialSplitBoundaryRepresentative (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {T : C} (x : T ⟶ limit S.X₃) :
    T ⟶ sequentialProduct S.X₁ :=
  (sequentialSplitBoundaryLift S h x ≫ sequentialDifference S.X₂) ≫
    sequentialSplitProductRetraction S h

/-- **The representative has the original snake-lifting equation.** Its product
inclusion is the original difference of the actual lifted quotient. This follows
from the native product splitting and the zero quotient established above,
without an expected boundary equation as a hypothesis.

Source: derived here. -/
theorem sequentialSplitBoundaryRepresentative_f (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {T : C} (x : T ⟶ limit S.X₃) :
    sequentialSplitBoundaryRepresentative S h x ≫ sequentialProductMap S.f =
      sequentialSplitBoundaryLift S h x ≫ sequentialDifference S.X₂ := by
  change ((sequentialSplitBoundaryLift S h x ≫ sequentialDifference S.X₂) ≫
    sequentialSplitProductRetraction S h) ≫ sequentialProductMap S.f =
      sequentialSplitBoundaryLift S h x ≫ sequentialDifference S.X₂
  rw [Category.assoc, (sequentialProductRowSplitting S h).r_f, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc, sequentialSplitBoundaryLift_difference_g,
    zero_comp, sub_zero]

/-- **The actual split representative computes the positive Roos boundary.**
For coherent \(x:T\to\lim S.X_3\), its cokernel class is exactly
\(\partial_S\circ x\), where \(\partial_S\) is the published positive Roos
connecting map for the earned original short exact sequence. The native snake
primitive rule applies to the two constructed lifting equations above.

Source: derived here. -/
theorem sequentialSplitBoundaryRepresentative_connecting
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {T : C} (x : T ⟶ limit S.X₃) :
    x ≫ sequentialRoosConnecting S (sequentialShortExact_of_objectwiseSplitting S h) =
      sequentialSplitBoundaryRepresentative S h x ≫ sequentialLimOneπ S.X₁ :=
  sequentialRoosConnecting_eq S (sequentialShortExact_of_objectwiseSplitting S h)
    x (sequentialSplitBoundaryLift S h x) (sequentialSplitBoundaryRepresentative S h x)
    (sequentialSplitBoundaryLift_g S h x) (sequentialSplitBoundaryRepresentative_f S h x)

/-- **The first-product representative is endomorphism-linear in the testing morphism.**
For fixed original \(S,h,T\), the assignment \(x\mapsto\operatorname{rep}_{S,h}(x)\)
is linear over \(\operatorname{End}(T)^{\mathrm{op}}\). It is a native preadditive
coyoneda map of the actual limit-section-difference-retraction composite.
All displayed provider contexts are retained.

Source: derived here. -/
def sequentialSplitBoundaryRepresentativeLinear (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) (T : C) :
    (T ⟶ limit S.X₃) →ₗ[(End T)ᵐᵒᵖ] (T ⟶ sequentialProduct S.X₁) :=
  ((preadditiveCoyonedaObj T).map
    (sequentialSplitBoundaryRepresentative S h (𝟙 (limit S.X₃)))).hom

/-- **The linear representative retains the actual lift formula.** At every
\(x:T\to\lim S.X_3\), its value is the original split-product representative.
This follows by associativity of its native defining composite, under all displayed contexts.

Source: derived here. -/
theorem sequentialSplitBoundaryRepresentativeLinear_apply
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    (T : C) (x : T ⟶ limit S.X₃) :
    sequentialSplitBoundaryRepresentativeLinear S h T x =
      sequentialSplitBoundaryRepresentative S h x := by
  simp only [sequentialSplitBoundaryRepresentativeLinear, sequentialSplitBoundaryRepresentative,
    sequentialSplitBoundaryLift, Category.id_comp, Category.assoc]

/-- **The positive Roos boundary has actual linear cokernel coordinates.**
For original objectwise split \(S\) and testing object \(T\), take the cokernel
class of the linear first-product representative. This is a linear map into
\(\operatorname{Hom}(T,\lim^1_{\mathrm{Roos}} S.X_1)\), with all displayed contexts retained.

Source: derived here. -/
def sequentialSplitBoundaryCoordinate (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) (T : C) :
    (T ⟶ limit S.X₃) →ₗ[(End T)ᵐᵒᵖ] (T ⟶ sequentialLimOne S.X₁) :=
  (((preadditiveCoyonedaObj T).map (sequentialLimOneπ S.X₁)).hom).comp
    (sequentialSplitBoundaryRepresentativeLinear S h T)

/-- **The linear coordinates are the published positive boundary on every morphism.**
For coherent \(x:T\to\lim S.X_3\), the coordinate value is
\(\partial_S\circ x\). The original short exact sequence is earned from its
actual objectwise splitting; all displayed native contexts are retained.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_apply (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) (T : C) (x : T ⟶ limit S.X₃) :
    sequentialSplitBoundaryCoordinate S h T x =
      x ≫ sequentialRoosConnecting S (sequentialShortExact_of_objectwiseSplitting S h) := by
  change sequentialSplitBoundaryRepresentativeLinear S h T x ≫ sequentialLimOneπ S.X₁ = _
  rw [sequentialSplitBoundaryRepresentativeLinear_apply]
  exact (sequentialSplitBoundaryRepresentative_connecting S h x).symm

/-- **The linear cokernel coordinate is independent of actual splitting choices.**
For two objectwise splittings of the same original \(S\), the representative
cokernel maps agree at every testing object. Each is the same published positive
Roos boundary, and the earned short-exact proofs are propositionally irrelevant.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_independent
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h h' : SequentialObjectwiseSplitting S) (T : C) :
    sequentialSplitBoundaryCoordinate S h T = sequentialSplitBoundaryCoordinate S h' T := by
  apply LinearMap.ext
  intro x
  rw [sequentialSplitBoundaryCoordinate_apply, sequentialSplitBoundaryCoordinate_apply]

end CategoryTheory.Limits
