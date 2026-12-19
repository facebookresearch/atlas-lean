/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCoherentProductLift
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRoosBoundaryCoordinates

/-!
# Actual difference primitives and coherent middle-limit lifts

Let \(A\to B\to C\) be a short complex of inverse towers with an actual
splitting at every object. For \(x:U\to\lim C\), its chosen product lift
\(L_h(x)\) has an \(A\)-valued difference representative \(r_h(x)\).
A primitive \(a d_A=r_h(x)\) corrects this lift to
\(L_h(x)-aP(f)\), whose difference is zero.

This constructs an actual coherent middle-limit lift. Conversely, every
middle-limit lift supplies its unique primitive for the chosen splitting.
No projectivity is needed when the primitive is supplied as data.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Primitives of the actual boundary representative.** For a tower
short complex \(S\), objectwise splitting \(h\), and \(x:U\to\lim S_3\),
this type retains a map \(a:U\to P_{S_1}\) satisfying
\(a d_{S_1}=r_h(x)\). The categorical hypotheses are those stated above.

Source: derived here. -/
abbrev SequentialBoundaryPrimitive (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :=
  {a : U ⟶ sequentialProduct S.X₁ //
    a ≫ sequentialDifference S.X₁ = sequentialSplitBoundaryRepresentative S h x}

/-- **Actual coherent middle lifts.** For the same tower short complex
and an arbitrary \(x:U\to\lim S_3\), this type retains
\(y:U\to\lim S_2\) with \(y\lim(g)=x\). The type makes no existence claim.

Source: derived here. -/
abbrev SequentialCoherentLift (S : ShortComplex (ℕᵒᵖ ⥤ C)) {U : C}
    (x : U ⟶ limit S.X₃) :=
  {y : U ⟶ limit S.X₂ // y ≫ limMap S.g = x}

/-- **Recovery inside the product kernel.** For the actual splitting of
\(S\), a map \(d:U\to P_{S_2}\) with \(dP(g)=0\) satisfies
\((dR_h)P(f)=d\). This is the original splitting decomposition.

Source: derived here. -/
theorem sequentialSplitProductRetraction_of_kernel
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S) {U : C}
    (d : U ⟶ sequentialProduct S.X₂) (hd : d ≫ sequentialProductMap S.g = 0) :
    (d ≫ sequentialSplitProductRetraction S h) ≫ sequentialProductMap S.f = d := by
  have hr : sequentialSplitProductRetraction S h ≫ sequentialProductMap S.f =
      𝟙 _ - sequentialProductMap S.g ≫ sequentialSplitProductSection S h :=
    (sequentialProductRowSplitting S h).r_f
  rw [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hd, zero_comp, sub_zero]

/-- **Corrected middle product.** For \(S,h,x\) as above and an actual
primitive \(a\), this is \(L_h(x)-aP(f):U\to P_{S_2}\). It uses the original
middle product and original tower inclusion.

Source: derived here. -/
def sequentialPrimitiveMiddleProduct (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) : U ⟶ sequentialProduct S.X₂ :=
  sequentialSplitBoundaryLift S h x - a.val ≫ sequentialProductMap S.f

/-- **A primitive removes the middle difference.** With \(S,h,x,a\) and
actual categorical hypotheses as above, the corrected product has zero
signed difference, so it is coherent in the original middle tower.

Source: derived here. -/
theorem sequentialPrimitiveMiddleProduct_difference
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U : C} (x : U ⟶ limit S.X₃) (a : SequentialBoundaryPrimitive S h x) :
    sequentialPrimitiveMiddleProduct S h x a ≫ sequentialDifference S.X₂ = 0 := by
  change (sequentialSplitBoundaryLift S h x - a.val ≫ sequentialProductMap S.f) ≫
    sequentialDifference S.X₂ = 0
  rw [Preadditive.sub_comp, Category.assoc, sequentialDifference_naturality,
    ← Category.assoc, a.property, sequentialSplitBoundaryRepresentative_f, sub_self]

/-- **The corrected product has the same quotient.** For the same data,
its image under \(P(g)\) is \(xL_{S_3}\); subtracting the primitive changes
only the left-tower component.

Source: derived here. -/
theorem sequentialPrimitiveMiddleProduct_g (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    sequentialPrimitiveMiddleProduct S h x a ≫ sequentialProductMap S.g =
      x ≫ sequentialLimitToProduct S.X₃ := by
  have hfg : sequentialProductMap S.f ≫ sequentialProductMap S.g = 0 :=
    (sequentialProductRow S).zero
  change (sequentialSplitBoundaryLift S h x - a.val ≫ sequentialProductMap S.f) ≫
    sequentialProductMap S.g = _
  rw [Preadditive.sub_comp, Category.assoc, hfg, comp_zero, sub_zero,
    sequentialSplitBoundaryLift_g]

/-- **A primitive constructs a coherent lift.** For arbitrary test object
\(U\), the corrected middle product factors through the existing chosen
limit and gives \(y\lim(g)=x\). An actual primitive is the sole extra datum.

Source: derived here. -/
def sequentialPrimitiveToLift (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) : SequentialCoherentLift S x := by
  refine ⟨sequentialCoherentProductLift S.X₂ (sequentialPrimitiveMiddleProduct S h x a)
    (sequentialPrimitiveMiddleProduct_difference S h x a), ?_⟩
  apply (cancel_mono (sequentialLimitToProduct S.X₃)).mp
  rw [Category.assoc, ← sequentialLimitToProduct_naturality,
    ← Category.assoc, sequentialCoherentProductLift_toProduct,
    sequentialPrimitiveMiddleProduct_g]

/-- **Product readout of the coherent lift.** For the same actual
\(S,h,x,a\), the underlying map of the constructed lift followed by
\(L_{S_2}\) is \(L_h(x)-aP(f)\).

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialPrimitiveToLift_toProduct (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    (sequentialPrimitiveToLift S h x a).val ≫ sequentialLimitToProduct S.X₂ =
      sequentialPrimitiveMiddleProduct S h x a :=
  sequentialCoherentProductLift_toProduct _ _ _

/-- **A coherent lift determines its primitive.** For \(y\lim(g)=x\),
apply the actual product retraction to
\(L_h(x)-yL_{S_2}\). Its difference is \(r_h(x)\), without projectivity
of \(U\) or any choice of a new middle tower.

Source: derived here. -/
def sequentialLiftToPrimitive (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y : SequentialCoherentLift S x) : SequentialBoundaryPrimitive S h x := by
  let d := sequentialSplitBoundaryLift S h x - y.val ≫ sequentialLimitToProduct S.X₂
  have hd : d ≫ sequentialProductMap S.g = 0 := by
    dsimp [d]
    rw [Preadditive.sub_comp, sequentialSplitBoundaryLift_g, Category.assoc,
      sequentialLimitToProduct_naturality, ← Category.assoc, y.property, sub_self]
  refine ⟨d ≫ sequentialSplitProductRetraction S h, ?_⟩
  letI : Mono (sequentialProductMap S.f) := (sequentialProductRowSplitting S h).mono_f
  apply (cancel_mono (sequentialProductMap S.f)).mp
  calc
    ((d ≫ sequentialSplitProductRetraction S h) ≫ sequentialDifference S.X₁) ≫
        sequentialProductMap S.f =
        ((d ≫ sequentialSplitProductRetraction S h) ≫ sequentialProductMap S.f) ≫
          sequentialDifference S.X₂ := by
      rw [Category.assoc, ← sequentialDifference_naturality, ← Category.assoc]
    _ = d ≫ sequentialDifference S.X₂ := by
      rw [sequentialSplitProductRetraction_of_kernel S h d hd]
    _ = sequentialSplitBoundaryLift S h x ≫ sequentialDifference S.X₂ := by
      dsimp [d]
      rw [Preadditive.sub_comp, Category.assoc,
        sequentialLimitToProduct_comp_difference, comp_zero, sub_zero]
    _ = sequentialSplitBoundaryRepresentative S h x ≫ sequentialProductMap S.f :=
      (sequentialSplitBoundaryRepresentative_f S h x).symm

/-- **Inclusion readout of the recovered primitive.** With the same
\(S,h,x,y\), postcomposition of its primitive by \(P(f)\) gives exactly
\(L_h(x)-yL_{S_2}\).

Source: derived here. -/
@[reassoc]
theorem sequentialLiftToPrimitive_f (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y : SequentialCoherentLift S x) :
    (sequentialLiftToPrimitive S h x y).val ≫ sequentialProductMap S.f =
      sequentialSplitBoundaryLift S h x - y.val ≫ sequentialLimitToProduct S.X₂ := by
  apply sequentialSplitProductRetraction_of_kernel
  rw [Preadditive.sub_comp, sequentialSplitBoundaryLift_g, Category.assoc,
    sequentialLimitToProduct_naturality, ← Category.assoc, y.property, sub_self]

end CategoryTheory.Limits
