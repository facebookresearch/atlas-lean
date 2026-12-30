/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalConnectingDifferential
public import Mathlib.Algebra.Homology.Embedding.Splitting

/-!
# Degreewise splitting of an extended successor partial-total step

The raw successor filtration is degreewise split.  This file transports that
splitting through the standard chain-to-cochain embedding and exposes its
supported section and retraction coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

/-- The canonical degreewise splitting of the extended successor filtration
step. -/
noncomputable def partialTotalSuccessorCochainSplitting
    (m : ℕ) (i : ℤ) :
    ((B.partialTotalStepCochainShortComplex (m + 1)).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) i)).Splitting := by
  rw [B.partialTotalStepCochainShortComplex_succ]
  exact ComplexShape.embeddingDownNat.splittingExtend
    (fun k => B.partialTotalSuccDegreeSplitting m k) i

set_option backward.isDefEq.respectTransparency false in
/-- At supported cochain degree `−k`, the successor splitting section is
heterogeneously equal to the raw new-row section
`partialTotalRowQuotientSectionF (m + 1) k`, preceded by the row extension chart
and followed by the inverse successor-stage extension chart. -/
theorem partialTotalSuccessorCochainSplitting_s (m k : ℕ) :
    HEq
      (B.partialTotalSuccessorCochainSplitting m
        (ComplexShape.embeddingDownNat.f k)).s
      (((B.totalRow (m + 1)).extendXIso
          ComplexShape.embeddingDownNat
          (i := k) (i' := ComplexShape.embeddingDownNat.f k) rfl).hom ≫
        B.partialTotalRowQuotientSectionF (m + 1) k ≫
        ((B.partialTotal (m + 1)).extendXIso
          ComplexShape.embeddingDownNat
          (i := k) (i' := ComplexShape.embeddingDownNat.f k) rfl).inv) := by
  dsimp only [partialTotalSuccessorCochainSplitting]
  rw [ComplexShape.Embedding.splittingExtend_apply ComplexShape.embeddingDownNat
    (fun n => B.partialTotalSuccDegreeSplitting m n) (i₁ := k) rfl]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At `i = −k`, the successor splitting retraction is heterogeneously equal to
the raw previous-stage retraction `partialTotalSuccRetractionF m k`, preceded by
the successor-stage extension chart and followed by the inverse preceding-stage
extension chart. -/
theorem partialTotalSuccessorCochainSplitting_r
    (m k : ℕ) {i : ℤ}
    (h : ComplexShape.embeddingDownNat.f k = i) :
    HEq (B.partialTotalSuccessorCochainSplitting m i).r
      (((B.partialTotal (m + 1)).extendXIso
          ComplexShape.embeddingDownNat
          (i := k) (i' := i) h).hom ≫
        B.partialTotalSuccRetractionF m k ≫
        ((B.partialTotal m).extendXIso
          ComplexShape.embeddingDownNat
          (i := k) (i' := i) h).inv) := by
  dsimp only [partialTotalSuccessorCochainSplitting]
  rw [ComplexShape.Embedding.splittingExtend_apply ComplexShape.embeddingDownNat
    (fun n => B.partialTotalSuccDegreeSplitting m n) h]
  rfl

end HomologicalComplex₂

end
