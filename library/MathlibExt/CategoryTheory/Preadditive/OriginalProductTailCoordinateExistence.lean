/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.CountablePrefixQuotient
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Tail-coordinate product existence from the original prefix kernel

An actual countable product and its original finite-prefix projection already
supply the product of the original coordinates $i\ge p$: its limit cone is the
original prefix kernel. The lift extends a tail cone by zero on indices $i<p$
and then uses the native kernel universal property. No additional tail-product
existence assumption or expected coordinate isomorphism is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.Pi

variable {C : Type*} [Category* C] [Preadditive C] [HasKernels C]
  (X : ℕ → C) [HasProduct X] (p : ℕ) [HasProduct (fun i : Fin p => X i.val)]

local notation "pr" => finitePrefixProjection p X

/-- **The original prefix-kernel tail-coordinate cone.** Its point is the
actual native prefix kernel, and its leg at $i\ge p$ is the original inclusion
followed by the original absolute product projection.

Source: derived here. -/
def originalProductTailCoordinateFan : Fan (fun i : {i : ℕ // p ≤ i} => X i.val) :=
  Fan.mk (kernel pr) (fun i => kernel.ι pr ≫ Pi.π X i.val)

/-- **An actual cone over tail coordinates extends to the original product.**
The extension has zero original coordinates below $p$ and the original cone legs
at every absolute coordinate $i\ge p$.

Source: derived here. -/
def originalTailConeZeroExtension
    (s : Fan (fun i : {i : ℕ // p ≤ i} => X i.val)) : s.pt ⟶ ∏ᶜ X :=
  Pi.lift (fun i => if hi : p ≤ i then s.π.app ⟨⟨i, hi⟩⟩ else 0)

/-- **The extended cone has zero original finite prefix.** Each finite prefix
coordinate is below $p$, so its actual cone leg is zero.

Source: derived here. -/
lemma originalTailConeZeroExtension_prefix
    (s : Fan (fun i : {i : ℕ // p ≤ i} => X i.val)) :
    originalTailConeZeroExtension X p s ≫ pr = 0 := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, finitePrefixProjection, Pi.map'_comp_π,
    Category.comp_id, originalTailConeZeroExtension, Pi.lift_comp_π]
  rw [dif_neg (by omega)]
  simp

/-- **The original prefix kernel is the tail-coordinate product.** Lift every
original cone by zero extension into the actual prefix kernel. Uniqueness is
checked at every original product coordinate, with below-cut coordinates zero
by the original kernel equation.

Source: derived here. -/
def originalProductTailCoordinateFanIsLimit : IsLimit (originalProductTailCoordinateFan X p) where
  lift s := kernel.lift pr (originalTailConeZeroExtension X p s)
    (originalTailConeZeroExtension_prefix X p s)
  fac s i := by
    rcases i with ⟨i⟩
    simp only [originalProductTailCoordinateFan, Fan.mk_π_app, Category.assoc,
      kernel.lift_ι_assoc, originalTailConeZeroExtension, Pi.lift_comp_π, dif_pos i.property]
  uniq s f hf := by
    apply (cancel_mono (kernel.ι pr)).1
    rw [kernel.lift_ι]
    apply Pi.hom_ext
    intro i
    by_cases hi : p ≤ i
    · have h := hf ⟨⟨i, hi⟩⟩
      simpa only [originalProductTailCoordinateFan, Fan.mk_π_app, Category.assoc,
        originalTailConeZeroExtension, Pi.lift_comp_π, dif_pos hi] using h
    · have hip : i < p := Nat.lt_of_not_ge hi
      have h := congrArg (fun g => f ≫ g ≫ Pi.π (fun k : Fin p => X k.val) ⟨i, hip⟩)
        (kernel.condition pr)
      simp only [Category.assoc, finitePrefixProjection, Pi.map'_comp_π,
        Category.comp_id, comp_zero, zero_comp] at h
      simpa only [originalTailConeZeroExtension, Pi.lift_comp_π, dif_neg hi] using h

/-- **Existence of the actual original tail-coordinate product.** The native
limit cone above supplies this product from only the original full product,
finite prefix and its kernel.

Source: derived here. -/
def originalProductTailCoordinatesHasProduct :
    HasProduct (fun i : {i : ℕ // p ≤ i} => X i.val) :=
  HasLimit.mk ⟨originalProductTailCoordinateFan X p, originalProductTailCoordinateFanIsLimit X p⟩

end CategoryTheory.Limits.Pi
