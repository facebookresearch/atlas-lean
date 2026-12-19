/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ProductDifferenceDefectPreservation
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Original product differences under restriction of scalars

For an arbitrary ring homomorphism R → S, the native restriction functor
retains the underlying transition maps. Its actual product comparison
intertwines the first-minus-shift differences. Local kernel and cokernel
comparison diagrams follow from native preservation, without flatness
or injectivity of the ring homomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.Pi

variable {R S : Type u} [Ring R] [Ring S]

/-- Let σ : R →+* S and let X : ℕ → ModuleCat S be the original tower
with bₙ : Xₙ₊₁ ⟶ Xₙ. Native restriction of scalars has unchanged
underlying maps, and its actual product comparison intertwines the
original first-minus-bond difference with the restricted difference. -/
lemma restrictScalars_productDifference (σ : R →+* S)
    (X : ℕ → ModuleCat.{u} S) (b : ∀ n, X (n + 1) ⟶ X n) :
    (restrictScalars σ).map (reindexedDifference X Nat.succ b) ≫
        piComparison (restrictScalars σ) X =
      piComparison (restrictScalars σ) X ≫
        reindexedDifference (fun n => (restrictScalars σ).obj (X n)) Nat.succ
          (fun n => (restrictScalars σ).map (b n)) :=
  piComparison_reindexedDifference (restrictScalars σ) X Nat.succ b

/-- In the same σ,X,b context, the native kernel map of the actual
restriction product square is an isomorphism. Restriction preserves
the particular product by its native limit instance; this does not
assert that extension of scalars preserves any product or kernel. -/
lemma restrictScalars_productDifferenceKernelMap_isIso (σ : R →+* S)
    (X : ℕ → ModuleCat.{u} S) (b : ∀ n, X (n + 1) ⟶ X n) :
    IsIso (kernel.map _ _ (piComparison (restrictScalars σ) X)
      (piComparison (restrictScalars σ) X)
      (piComparison_reindexedDifference (restrictScalars σ) X Nat.succ b)) := by
  exact productDifferenceKernelMap_isIso (restrictScalars σ) X Nat.succ b

/-- The native cokernel map of the same actual restricted product
square is also an isomorphism. The product endpoint maps are native
comparison isomorphisms, with no assumption on σ's inverse or flatness. -/
lemma restrictScalars_productDifferenceCokernelMap_isIso (σ : R →+* S)
    (X : ℕ → ModuleCat.{u} S) (b : ∀ n, X (n + 1) ⟶ X n) :
    IsIso (cokernel.map _ _ (piComparison (restrictScalars σ) X)
      (piComparison (restrictScalars σ) X)
      (piComparison_reindexedDifference (restrictScalars σ) X Nat.succ b)) := by
  exact productDifferenceCokernelMap_isIso (restrictScalars σ) X Nat.succ b

/-- Restriction of scalars preserves the kernel-completion comparison
for the original difference δ of X,b. The map is the native kernel
comparison followed by the kernel map of the actual product square.
All preservation comes from restriction's native limit construction. -/
lemma restrictScalars_productDifferenceKernelCompletion_isIso (σ : R →+* S)
    (X : ℕ → ModuleCat.{u} S) (b : ∀ n, X (n + 1) ⟶ X n) :
    IsIso (kernelComparison (reindexedDifference X Nat.succ b) (restrictScalars σ) ≫
      kernel.map _ _ (piComparison (restrictScalars σ) X)
        (piComparison (restrictScalars σ) X)
        (piComparison_reindexedDifference (restrictScalars σ) X Nat.succ b)) := by
  exact productDifferenceKernelCompletionComparison_isIso (restrictScalars σ) X Nat.succ b

end ModuleCat
