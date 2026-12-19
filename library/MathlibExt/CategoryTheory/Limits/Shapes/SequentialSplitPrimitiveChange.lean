/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitPrimitiveEquivalence
public meta import Mathlib.Tactic.Abel

/-!
# Explicit change of splitting for sequential boundary primitives

Two actual objectwise splittings of the same tower short complex give product
lifts whose difference lies in the product kernel. Applying the second
retraction gives an explicit correction \(c_{h,h'}(x)\). Its signed difference
is the difference of the two raw boundary representatives.

Changing a primitive by subtraction of this correction preserves the actual
middle-limit lift. The correction satisfies an additive cocycle law; the
primitive-change equivalences satisfy the corresponding composition law.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Precomposition of the actual product section lift.** For an
actual split sequence \(S,h\), \(u:V\to U\), and \(x:U\to\lim S_3\), the
chosen product lift of \(ux\) is \(uL_h(x)\), in the original middle product.

Source: derived here. -/
theorem sequentialSplitBoundaryLift_comp_left
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialSplitBoundaryLift S h (u ≫ x) = u ≫ sequentialSplitBoundaryLift S h x := by
  simp only [sequentialSplitBoundaryLift, Category.assoc]

/-- **Precomposition of the raw representative.** For an actual split
sequence \(S,h\), \(u:V\to U\), and \(x:U\to\lim S_3\), the raw representative
of \(ux\) is \(u r_h(x)\). The category has the stated products and limits.

Source: derived here. -/
theorem sequentialSplitBoundaryRepresentative_comp_left
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialSplitBoundaryRepresentative S h (u ≫ x) =
      u ≫ sequentialSplitBoundaryRepresentative S h x := by
  simp only [sequentialSplitBoundaryRepresentative, sequentialSplitBoundaryLift, Category.assoc]

/-- **Actual correction between two splittings.** For the same sequence
\(S\), actual splittings \(h,h'\), and \(x:U\to\lim S_3\), this is
\((L_h(x)-L_{h'}(x))R_{h'}:U\to P_{S_1}\). No compatibility between the
splittings is imposed.

Source: derived here. -/
def sequentialSplittingCorrection (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h h' : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    U ⟶ sequentialProduct S.X₁ :=
  (sequentialSplitBoundaryLift S h x - sequentialSplitBoundaryLift S h' x) ≫
    sequentialSplitProductRetraction S h'

/-- **Inclusion readout of the correction.** For \(S,h,h',x\) above,
\(c_{h,h'}(x)P(f)=L_h(x)-L_{h'}(x)\). The two lifts have the same quotient,
so the original product splitting recovers their difference.

Source: derived here. -/
@[reassoc]
theorem sequentialSplittingCorrection_f (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h h' : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    sequentialSplittingCorrection S h h' x ≫ sequentialProductMap S.f =
      sequentialSplitBoundaryLift S h x - sequentialSplitBoundaryLift S h' x := by
  apply sequentialSplitProductRetraction_of_kernel
  rw [Preadditive.sub_comp, sequentialSplitBoundaryLift_g, sequentialSplitBoundaryLift_g,
    sub_self]

/-- **An explicit primitive for the change of representative.** For the
same actual data, \(c_{h,h'}(x)d_{S_1}=r_h(x)-r_{h'}(x)\). This strengthens
choice independence of the cokernel class to an actual difference primitive.

Source: derived here. -/
@[reassoc]
theorem sequentialSplittingCorrection_difference (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h h' : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    sequentialSplittingCorrection S h h' x ≫ sequentialDifference S.X₁ =
      sequentialSplitBoundaryRepresentative S h x -
        sequentialSplitBoundaryRepresentative S h' x := by
  letI : Mono (sequentialProductMap S.f) := (sequentialProductRowSplitting S h).mono_f
  apply (cancel_mono (sequentialProductMap S.f)).mp
  rw [Category.assoc, ← sequentialDifference_naturality, ← Category.assoc,
    sequentialSplittingCorrection_f, Preadditive.sub_comp, Preadditive.sub_comp,
    sequentialSplitBoundaryRepresentative_f, sequentialSplitBoundaryRepresentative_f]

/-- **Identity correction.** In the same category and for the same
\(S,h,x\), changing a splitting to itself gives the zero product map.

Source: derived here. -/
@[simp]
theorem sequentialSplittingCorrection_self (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    sequentialSplittingCorrection S h h x = 0 := by
  simp only [sequentialSplittingCorrection, sub_self, zero_comp]

/-- **Additive cocycle of splitting corrections.** For three actual
splittings \(h_0,h_1,h_2\) of \(S\), the corrections on the same
\(x:U\to\lim S_3\) satisfy \(c_{01}+c_{12}=c_{02}\).

Source: derived here. -/
theorem sequentialSplittingCorrection_cocycle (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h₀ h₁ h₂ : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    sequentialSplittingCorrection S h₀ h₁ x + sequentialSplittingCorrection S h₁ h₂ x =
      sequentialSplittingCorrection S h₀ h₂ x := by
  letI : Mono (sequentialProductMap S.f) := (sequentialProductRowSplitting S h₀).mono_f
  apply (cancel_mono (sequentialProductMap S.f)).mp
  rw [Preadditive.add_comp, sequentialSplittingCorrection_f,
    sequentialSplittingCorrection_f, sequentialSplittingCorrection_f]
  abel

/-- **Contravariance of the actual correction.** For \(u:V\to U\) and
\(x:U\to\lim S_3\), the correction of \(ux\) is \(u c_{h,h'}(x)\), with
the same two actual splittings and arbitrary test objects.

Source: derived here. -/
theorem sequentialSplittingCorrection_precompose (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h h' : SequentialObjectwiseSplitting S) {U V : C}
    (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialSplittingCorrection S h h' (u ≫ x) =
      u ≫ sequentialSplittingCorrection S h h' x := by
  simp only [sequentialSplittingCorrection, sequentialSplitBoundaryLift,
    Category.assoc, Preadditive.comp_sub, Preadditive.sub_comp]

/-- **Change of primitive coordinates.** For \(S,h,h',x\), the two
primitive types are equivalent by passing through their common space of
actual coherent middle-limit lifts. No existence premise is required.

Source: derived here. -/
def sequentialPrimitiveChangeEquiv (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h h' : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    SequentialBoundaryPrimitive S h x ≃ SequentialBoundaryPrimitive S h' x :=
  (sequentialPrimitiveLiftEquiv S h x).trans (sequentialPrimitiveLiftEquiv S h' x).symm

/-- **Explicit change formula.** For an actual primitive \(a\) of
\(r_h(x)\), its \(h'\)-coordinate is \(a-c_{h,h'}(x)\). The sign agrees
with the middle correction \(L_h(x)-aP(f)\).

Source: derived here. -/
theorem sequentialPrimitiveChangeEquiv_val (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h h' : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    (sequentialPrimitiveChangeEquiv S h h' x a).val =
      a.val - sequentialSplittingCorrection S h h' x := by
  change (sequentialLiftToPrimitive S h' x (sequentialPrimitiveToLift S h x a)).val = _
  letI : Mono (sequentialProductMap S.f) := (sequentialProductRowSplitting S h').mono_f
  apply (cancel_mono (sequentialProductMap S.f)).mp
  rw [sequentialLiftToPrimitive_f, sequentialPrimitiveToLift_toProduct]
  dsimp [sequentialPrimitiveMiddleProduct]
  rw [Preadditive.sub_comp, sequentialSplittingCorrection_f]
  abel

/-- **The actual limit lift is unchanged.** For the preceding primitive
change, the \(h'\)-corrected lift is exactly the original \(h\)-corrected
map \(U\to\lim S_2\), not merely an equal cokernel class.

Source: derived here. -/
@[simp]
theorem sequentialPrimitiveChangeEquiv_toLift (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h h' : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    sequentialPrimitiveToLift S h' x (sequentialPrimitiveChangeEquiv S h h' x a) =
      sequentialPrimitiveToLift S h x a :=
  sequentialPrimitiveToLift_ofLift S h' x _

/-- **Identity primitive change.** With fixed \(S,h,x\), changing the
primitive chart to itself is the identity on every actual primitive.

Source: derived here. -/
@[simp]
theorem sequentialPrimitiveChangeEquiv_self (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    sequentialPrimitiveChangeEquiv S h h x a = a := by
  apply sequentialPrimitiveToLift_injective S h x
  rw [sequentialPrimitiveChangeEquiv_toLift]

/-- **Composition of primitive changes.** For three actual splittings
of \(S\), changing a primitive first from \(h_0\) to \(h_1\), then to
\(h_2\), is exactly the direct change from \(h_0\) to \(h_2\).

Source: derived here. -/
theorem sequentialPrimitiveChangeEquiv_cocycle (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h₀ h₁ h₂ : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h₀ x) :
    sequentialPrimitiveChangeEquiv S h₁ h₂ x (sequentialPrimitiveChangeEquiv S h₀ h₁ x a) =
      sequentialPrimitiveChangeEquiv S h₀ h₂ x a := by
  apply sequentialPrimitiveToLift_injective S h₂ x
  rw [sequentialPrimitiveChangeEquiv_toLift, sequentialPrimitiveChangeEquiv_toLift,
    sequentialPrimitiveChangeEquiv_toLift]

end CategoryTheory.Limits
