/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitCoherentLift
public meta import Mathlib.Tactic.Abel

/-!
# Primitive coordinates on the space of coherent lifts

For an actual objectwise split tower sequence and fixed \(x:U\to\lim S_3\),
primitives of its chosen boundary representative are in bijection with
coherent lifts of \(x\) to the original middle limit. These inverse maps
hold for arbitrary \(U\); existence is kept separate.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Recovery of the supplied primitive.** For \(S,h,x\) as above, convert
an actual primitive \(a\) to a coherent lift and recover its primitive.
The result is \(a\), including its original underlying product map.

Source: derived here. -/
@[simp]
theorem sequentialLiftToPrimitive_toLift (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    sequentialLiftToPrimitive S h x (sequentialPrimitiveToLift S h x a) = a := by
  apply Subtype.ext
  letI : Mono (sequentialProductMap S.f) := (sequentialProductRowSplitting S h).mono_f
  apply (cancel_mono (sequentialProductMap S.f)).mp
  rw [sequentialLiftToPrimitive_f, sequentialPrimitiveToLift_toProduct]
  dsimp [sequentialPrimitiveMiddleProduct]
  abel

/-- **Recovery of the supplied coherent lift.** For the same data,
extracting the primitive of \(y\) and correcting the chosen product lift
recovers exactly \(y:U\to\lim S_2\).

Source: derived here. -/
@[simp]
theorem sequentialPrimitiveToLift_ofLift (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y : SequentialCoherentLift S x) :
    sequentialPrimitiveToLift S h x (sequentialLiftToPrimitive S h x y) = y := by
  apply Subtype.ext
  apply (cancel_mono (sequentialLimitToProduct S.X₂)).mp
  rw [sequentialPrimitiveToLift_toProduct]
  dsimp [sequentialPrimitiveMiddleProduct]
  rw [sequentialLiftToPrimitive_f]
  abel

/-- **Primitive and coherent-lift equivalence.** Under the actual
categorical hypotheses and objectwise splitting, there is a bijection
\(\{a\mid a d_{S_1}=r_h(x)\}\cong\{y\mid y\lim(g)=x\}\).
It uses the original difference and chosen limits and assumes no lift exists.

Source: derived here. -/
def sequentialPrimitiveLiftEquiv (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    SequentialBoundaryPrimitive S h x ≃ SequentialCoherentLift S x where
  toFun := sequentialPrimitiveToLift S h x
  invFun := sequentialLiftToPrimitive S h x
  left_inv := sequentialLiftToPrimitive_toLift S h x
  right_inv := sequentialPrimitiveToLift_ofLift S h x

/-- **A lift exists precisely when a primitive exists.** For arbitrary
\(U\) and the same actual \(S,h,x\), nonempty primitive and coherent-lift
types are equivalent. No zero-class-to-primitive implication is used here.

Source: derived here. -/
theorem sequentialPrimitive_nonempty_iff_lift (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    Nonempty (SequentialBoundaryPrimitive S h x) ↔ Nonempty (SequentialCoherentLift S x) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨sequentialPrimitiveLiftEquiv S h x a⟩
  · rintro ⟨y⟩
    exact ⟨(sequentialPrimitiveLiftEquiv S h x).symm y⟩

/-- **Underlying corrected product determines the lift.** In the same
setting, two actual primitives give equal coherent lifts exactly when their
underlying product maps are equal. The product inclusion is split monic.

Source: derived here. -/
theorem sequentialPrimitiveToLift_injective (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃) :
    Function.Injective (sequentialPrimitiveToLift S h x) :=
  (sequentialPrimitiveLiftEquiv S h x).injective

/-- **Forward equivalence readout.** For \(S,h,x,a\) as above, the
underlying map of the primitive-to-lift equivalence followed by \(L_{S_2}\)
is \(L_h(x)-aP(f)\).

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialPrimitiveLiftEquiv_toProduct (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    (sequentialPrimitiveLiftEquiv S h x a).val ≫ sequentialLimitToProduct S.X₂ =
      sequentialSplitBoundaryLift S h x - a.val ≫ sequentialProductMap S.f :=
  sequentialPrimitiveToLift_toProduct S h x a

end CategoryTheory.Limits
