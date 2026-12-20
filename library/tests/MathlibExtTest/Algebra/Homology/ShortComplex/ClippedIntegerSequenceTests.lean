/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactSequence
public import MathlibExt.Algebra.Homology.ShortComplex.ChangeObjects
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# A clipped integer sequence with nonzero endpoint classes

Clip `0 → ℤ → ℤ² → ℤ → 0`, with inclusion into the first coordinate and projection onto
the second. The class of `1` in the left cokernel and the lifted `1` in the right kernel
are both nonzero. Multiplication by three induces the corresponding nonzero map of clips.
Swapping the middle coordinates transports exactness and changes the induced map on
`(1,2)` to `(6,3)` when the target coordinates are left unchanged.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits
open scoped ZeroObject

namespace ClippedIntegerSequenceTests

private abbrev C := ModuleCat ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev P := ModuleCat.of ℤ (ℤ × ℤ)
private def inclusion : Z ⟶ P := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def projection : P ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private abbrev sequence : ComposableArrows C 4 :=
  ComposableArrows.mk₄ (0 : (0 : C) ⟶ Z) inclusion projection (0 : Z ⟶ (0 : C))

private lemma sequence_complex : sequence.IsComplex where
  zero i hi := by
    have hbound : i ≤ 2 := by omega
    interval_cases i
    · change (0 : (0 : C) ⟶ Z) ≫ inclusion = 0
      simp
    · change inclusion ≫ projection = 0
      ext x
      rfl
    · change projection ≫ (0 : Z ⟶ (0 : C)) = 0
      simp

private lemma sequence_exact : sequence.Exact where
  toIsComplex := sequence_complex
  exact i hi := by
    have hbound : i ≤ 2 := by omega
    interval_cases i
    · change (ShortComplex.mk (0 : (0 : C) ⟶ Z) inclusion (by simp)).Exact
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x hx
      change (x, 0) = (0, 0) at hx
      have hz : x = 0 := congrArg Prod.fst hx
      subst x
      exact ⟨0, rfl⟩
    · change (ShortComplex.mk inclusion projection (by ext x; rfl)).Exact
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      rintro ⟨x, y⟩ hy
      change y = 0 at hy
      subst y
      exact ⟨x, rfl⟩
    · change (ShortComplex.mk projection (0 : Z ⟶ (0 : C)) (by simp)).Exact
      apply (ShortComplex.moduleCat_exact_iff _).mpr
      intro x _
      exact ⟨(0, x), rfl⟩

private abbrev clip := sequence.middleKernelCokernelSequence sequence_complex
private def quotientOne : clip.X₁ :=
  (cokernel.π (sequence.map' 0 1 (Nat.le_succ 0) ((0 : Fin 4).isLt))).hom (1 : ℤ)
private def kernelOne : clip.X₃ := clip.g (0, 1)

private lemma left_value : clip.f quotientOne = (1, 0) := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (sequence.middleKernelCokernelSequence_π_f sequence_complex)) (1 : ℤ)
  change clip.f quotientOne = (1, 0) at h
  exact h

private lemma right_value :
    (kernel.ι (sequence.map' 3 4 (Nat.le_succ 3) (Nat.le_refl 4))).hom kernelOne = (1 : ℤ) := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (sequence.middleKernelCokernelSequence_g_ι sequence_complex)) (0, 1)
  change (kernel.ι (sequence.map' 3 4 (Nat.le_succ 3) (Nat.le_refl 4))).hom kernelOne = (1 : ℤ) at h
  exact h

example : clip.ShortExact :=
  sequence.middleKernelCokernelSequence_shortExact sequence_exact

example : quotientOne ≠ 0 := by
  intro h
  have hx := congrArg clip.f.hom h
  rw [left_value, map_zero] at hx
  have hfirst := congrArg Prod.fst hx
  norm_num at hfirst

example : kernelOne ≠ 0 := by
  intro h
  have hx := congrArg (kernel.ι (sequence.map' 3 4 (Nat.le_succ 3) (Nat.le_refl 4))).hom h
  rw [right_value, map_zero] at hx
  exact (by decide : (1 : ℤ) ≠ 0) hx

private def sequenceMap : sequence ⟶ sequence := (3 : ℤ) • 𝟙 sequence
private abbrev clipMap :=
  ComposableArrows.middleKernelCokernelSequenceMap sequenceMap sequence_complex sequence_complex

private lemma middle_map : clipMap.τ₂ = (3 : ℤ) • 𝟙 P := by
  rw [ComposableArrows.middleKernelCokernelSequenceMap_τ₂]
  rfl

example : clipMap.τ₂ (1, 2) = (3, 6) := by
  rw [middle_map]
  change (3 : ℤ) • ((1 : ℤ), (2 : ℤ)) = _
  norm_num

example : clipMap.τ₁ quotientOne = (3 : ℤ) • quotientOne := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (ComposableArrows.middleKernelCokernelSequenceMap_π
        sequenceMap sequence_complex sequence_complex)) (1 : ℤ)
  change clipMap.τ₁ quotientOne =
    (cokernel.π (sequence.map' 0 1 (Nat.le_succ 0) ((0 : Fin 4).isLt))).hom ((3 : ℤ) • (1 : ℤ)) at h
  have hscalar : (cokernel.π (sequence.map' 0 1 (Nat.le_succ 0) ((0 : Fin 4).isLt))).hom (3 : ℤ) =
      (3 : ℤ) • quotientOne := by
    simpa [quotientOne, zsmul_eq_mul] using
      map_zsmul (cokernel.π (sequence.map' 0 1
        (Nat.le_succ 0) ((0 : Fin 4).isLt))).hom (3 : ℤ) (1 : ℤ)
  have hone : (3 : ℤ) • (1 : ℤ) = (3 : ℤ) := by norm_num
  exact h.trans ((congrArg (cokernel.π (sequence.map' 0 1
    (Nat.le_succ 0) ((0 : Fin 4).isLt))).hom hone).trans hscalar)

private def swapCoordinates : P ≅ P :=
  (LinearEquiv.prodComm ℤ ℤ ℤ).toModuleIso
private abbrev swapped := clip.changeObjects (Iso.refl _) swapCoordinates (Iso.refl _)

example : swapped.Exact :=
  (clip.changeObjects_exact_iff (Iso.refl _) swapCoordinates (Iso.refl _)).mpr
    (sequence.middleKernelCokernelSequence_shortExact sequence_exact).exact

example : swapped.f quotientOne = (0, 1) := by
  rw [ShortComplex.changeObjects_f]
  change swapCoordinates.hom (clip.f quotientOne) = _
  rw [left_value]
  rfl

private abbrev changedMap := ShortComplex.changeObjectsMap clipMap
  (Iso.refl _) swapCoordinates (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)

example : changedMap.τ₂ (1, 2) = (6, 3) := by
  rw [ShortComplex.changeObjectsMap_τ₂]
  change clipMap.τ₂ (swapCoordinates.inv (1, 2)) = _
  rw [middle_map]
  change (3 : ℤ) • ((2 : ℤ), (1 : ℤ)) = _
  norm_num

end ClippedIntegerSequenceTests
