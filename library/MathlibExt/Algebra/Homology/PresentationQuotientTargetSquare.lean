/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationQuotientElementLaws
public import MathlibExt.Algebra.Homology.PresentationObstructionRowMaps

/-!
# Quotient-object and target-map transport commute

The original presentation component acts by precomposition while the target
kernel map acts by postcomposition. Their native correction-cokernel maps
therefore commute. The same square retains all three components of the exact
Hom row and gives naturality of quotient-endomorphism operators in the target.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  {S T : ShortComplex D} {U V U' V' : D}
  (B : U ⟶ V) (B' : U' ⟶ V') (u : U ⟶ U') (v : V ⟶ V') (w : B ≫ v = u ≫ B')

/-- The two original precomposition/postcomposition routes commute on every correction class. -/
theorem presentationPullback_target_square (s : S ⟶ T) :
    presentationObstructionPullback B s ≫ S.presentationObstructionPushforward B B' u v w =
      T.presentationObstructionPushforward B B' u v w ≫ presentationObstructionPullback B' s := by
  apply (cancel_epi (cokernel.π (T.presentationCorrectionMap B))).1
  rw [presentationObstructionPullback_π_assoc, presentationObstructionPushforward_π,
    presentationObstructionPushforward_π_assoc, presentationObstructionPullback_π]
  apply ModuleCat.hom_ext
  ext k
  change (cokernel.π (S.presentationCorrectionMap B'))
      ((s.τ₁ ≫ k) ≫ kernel.map B B' u v w) =
    (cokernel.π (S.presentationCorrectionMap B'))
      (s.τ₁ ≫ (k ≫ kernel.map B B' u v w))
  rw [Category.assoc]

/-- Canonical quotient maps retain the same original target naturality square. -/
theorem projectivePresentationQuotientPullback_target_square [Projective S.X₂]
    (hT : T.ShortExact) (q : S.X₃ ⟶ T.X₃) :
    projectivePresentationQuotientPullback B hT q ≫
        S.presentationObstructionPushforward B B' u v w =
      T.presentationObstructionPushforward B B' u v w ≫
        projectivePresentationQuotientPullback B' hT q :=
  presentationPullback_target_square B B' u v w
    (S.projectivePresentationMapLift T hT q)

/-- The full exact Hom rows retain both original source and target transports. -/
theorem projectivePresentationQuotientRowMap_target_square
    [Projective S.X₂] [Projective T.X₂] (hS : S.ShortExact) (hT : T.ShortExact)
    (q : S.X₃ ⟶ T.X₃) :
    projectivePresentationQuotientRowMap B hS hT q ≫
        S.presentationLiftObstructionRowMap B B' u v w hS =
      T.presentationLiftObstructionRowMap B B' u v w hT ≫
        projectivePresentationQuotientRowMap B' hS hT q := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    ext x
    change (q ≫ x) ≫ u = q ≫ (x ≫ u)
    rw [Category.assoc]
  · apply ModuleCat.hom_ext
    ext x
    apply Subtype.ext
    change (q ≫ x.val) ≫ v = q ≫ (x.val ≫ v)
    rw [Category.assoc]
  · exact projectivePresentationQuotientPullback_target_square B B' u v w hT q

/-- Every original quotient endomorphism commutes with a target-square correction operator. -/
theorem projectivePresentationQuotientEnd_target_square [Projective S.X₂]
    (hS : S.ShortExact) (q : S.X₃ ⟶ S.X₃) :
    projectivePresentationQuotientPullback B hS q ≫
        S.presentationObstructionPushforward B B' u v w =
      S.presentationObstructionPushforward B B' u v w ≫
        projectivePresentationQuotientPullback B' hS q :=
  projectivePresentationQuotientPullback_target_square B B' u v w hS q

end CategoryTheory.ShortComplex
