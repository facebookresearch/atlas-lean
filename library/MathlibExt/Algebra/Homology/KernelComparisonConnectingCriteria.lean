/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermSequence

/-!
# Exactness criteria for the comparison connecting morphism

The six-term sequence gives separate criteria for zero, mono, epi and invertible connecting
maps. These conditions also describe the two preceding kernel maps. No comparison is assumed
invertible or monic in the construction of the sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  {X Y : C} (f : X ⟶ Y)
  [PreservesColimit (parallelPair (kernelComparison f F) 0) G]

local notation "U" => F.kernelComparisonLeftKernelMap G f
local notation "V" => F.kernelComparisonRightKernelMap G f
local notation "δ" => F.kernelComparisonConnectingMap G f
local notation "S" => F.kernelComparisonErrorComposition G f

/-- The right kernel map is epic exactly when the connecting morphism is zero. -/
theorem kernelComparisonRightKernelMap_epi_iff_connecting_zero :
    Epi V ↔ δ = 0 := by
  constructor
  · intro h
    letI : Epi V := h
    apply (cancel_epi V).1
    simpa only [comp_zero] using F.kernelComparisonRightKernelMap_comp_connecting G f
  · intro h
    have e := F.kernelComparisonSixTermSequence_exact G f
    let T := e.sc' 1 2 3
    have hT : T.Exact := e.exact' 1 2 3
    have hg : T.g = 0 := h
    change Epi T.f
    exact (T.exact_iff_epi hg).1 hT

/-- The left kernel map is invertible exactly when the right kernel map is zero. -/
theorem kernelComparisonLeftKernelMap_isIso_iff_right_zero :
    IsIso U ↔ V = 0 := by
  constructor
  · intro h
    letI : IsIso U := h
    apply (cancel_epi U).1
    simpa only [comp_zero] using F.kernelComparisonLeftKernelMap_comp_right G f
  · intro h
    have e := F.kernelComparisonSixTermSequence_exact G f
    let T := e.sc' 0 1 2
    have hT : T.Exact := e.exact' 0 1 2
    have hg : T.g = 0 := h
    letI : Epi U := (T.exact_iff_epi hg).1 hT
    exact isIso_of_mono_of_epi U

/-- The connecting morphism is monic exactly when the right kernel map is zero. -/
theorem kernelComparisonConnectingMap_mono_iff_right_zero :
    Mono δ ↔ V = 0 := by
  constructor
  · intro h
    letI : Mono δ := h
    apply (cancel_mono δ).1
    simpa only [zero_comp] using F.kernelComparisonRightKernelMap_comp_connecting G f
  · intro h
    have e := F.kernelComparisonSixTermSequence_exact G f
    let T := e.sc' 1 2 3
    have hT : T.Exact := e.exact' 1 2 3
    have hf : T.f = 0 := h
    change Mono T.g
    exact (T.exact_iff_mono hf).1 hT

/-- The connecting morphism is epic exactly when the first cokernel-error map is zero. -/
theorem kernelComparisonConnectingMap_epi_iff_cokernel_zero :
    Epi δ ↔ S.f = 0 := by
  constructor
  · intro h
    letI : Epi δ := h
    apply (cancel_epi δ).1
    simpa only [comp_zero] using F.kernelComparisonConnectingMap_comp_cokernel G f
  · intro h
    have e := F.kernelComparisonSixTermSequence_exact G f
    let T := e.sc' 2 3 4
    have hT : T.Exact := e.exact' 2 3 4
    have hg : T.g = 0 := h
    change Epi T.f
    exact (T.exact_iff_epi hg).1 hT

/-- The two neighboring zero maps characterize an invertible connecting morphism. -/
theorem kernelComparisonConnectingMap_isIso_iff :
    IsIso δ ↔ V = 0 ∧ S.f = 0 := by
  constructor
  · intro h
    letI : IsIso δ := h
    exact ⟨(F.kernelComparisonConnectingMap_mono_iff_right_zero G f).1 inferInstance,
      (F.kernelComparisonConnectingMap_epi_iff_cokernel_zero G f).1 inferInstance⟩
  · rintro ⟨hV, hS⟩
    letI : Mono δ := (F.kernelComparisonConnectingMap_mono_iff_right_zero G f).2 hV
    letI : Epi δ := (F.kernelComparisonConnectingMap_epi_iff_cokernel_zero G f).2 hS
    exact isIso_of_mono_of_epi δ

/-- The first kernel chart is invertible exactly when the connecting map is monic. -/
theorem kernelComparisonLeftKernelMap_isIso_iff_connecting_mono :
    IsIso U ↔ Mono δ :=
  (F.kernelComparisonLeftKernelMap_isIso_iff_right_zero G f).trans
    (F.kernelComparisonConnectingMap_mono_iff_right_zero G f).symm

end CategoryTheory.Functor
