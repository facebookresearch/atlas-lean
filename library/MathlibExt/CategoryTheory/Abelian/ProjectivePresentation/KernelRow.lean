/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Right exact coefficients on an actual projective presentation

The native projective presentation is an actual epimorphism from a
projective object. Its native kernel sequence is short exact. A right exact
additive coefficient functor preserves the cokernel and therefore the
middle exactness and last epimorphism. The native kernel comparison is
epic, while its injectivity measures whether the original kernel inclusion
remains monic. Preservation of kernels is not assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {X : C} (P : ProjectivePresentation X)

/-- The actual presentation epimorphism and native kernel inclusion form a short exact row. -/
lemma kernelSequence_shortExact : (ShortComplex.kernelSequence P.f).ShortExact where
  exact := ShortComplex.kernelSequence_exact P.f
  mono_f := inferInstance
  epi_g := by
    change Epi P.f
    infer_instance

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- Preserving the actual kernel-sequence cokernel earns mapped middle exactness. -/
lemma mapped_kernelSequence_exact :
    ((ShortComplex.kernelSequence P.f).map F).Exact :=
  (ShortComplex.kernelSequence_exact P.f).map_of_epi_of_preservesCokernel F
    (by change Epi P.f; infer_instance) inferInstance

/-- The actual mapped presentation remains epic by its preserved cokernel property. -/
lemma mapped_presentation_epi : Epi (F.map P.f) := by
  let S := ShortComplex.kernelSequence P.f
  letI : Epi S.g := by
    change Epi P.f
    infer_instance
  change Epi (F.map S.g)
  exact epi_of_isColimit_cofork
    (isColimitCoforkMapOfIsColimit' F S.zero (ShortComplex.kernelSequence_exact P.f).gIsCokernel)

/-- Mapped row exactness makes the original native kernel comparison epimorphic. -/
lemma kernelComparison_epi : Epi (kernelComparison P.f F) :=
  (mapped_kernelSequence_exact P F).epi_kernelLift

/-- The native comparison retains the original mapped kernel inclusion. -/
@[reassoc (attr := simp)]
lemma kernelComparison_inclusion :
    kernelComparison P.f F ≫ kernel.ι (F.map P.f) = F.map (kernel.ι P.f) :=
  kernelComparison_comp_ι P.f F

/-- Comparison invertibility is equivalent to monicity of the actual mapped kernel inclusion. -/
lemma kernelComparison_isIso_iff_mapped_inclusion_mono :
    IsIso (kernelComparison P.f F) ↔ Mono (F.map (kernel.ι P.f)) := by
  constructor
  · intro h
    letI := h
    rw [← kernelComparison_inclusion P F]
    infer_instance
  · intro h
    letI := h
    letI : Mono (kernelComparison P.f F) := by
      constructor
      intro W f g hfg
      apply (cancel_mono (F.map (kernel.ι P.f))).mp
      have h' := congrArg (fun u => u ≫ kernel.ι (F.map P.f)) hfg
      simpa only [Category.assoc, kernelComparison_inclusion] using h'
    letI := kernelComparison_epi P F
    exact isIso_of_mono_of_epi _

/-- The mapped presentation row is short exact precisely when its kernel inclusion remains monic. -/
lemma mapped_kernelSequence_shortExact_iff :
    ((ShortComplex.kernelSequence P.f).map F).ShortExact ↔
      Mono (F.map (kernel.ι P.f)) := by
  constructor
  · intro h
    exact h.mono_f
  · intro h
    exact ShortComplex.ShortExact.mk' (mapped_kernelSequence_exact P F)
      (by change Mono (F.map (kernel.ι P.f)); exact h)
      (by change Epi (F.map P.f); exact mapped_presentation_epi P F)

/-- The actual native kernel comparison detects whether the whole mapped row stays short exact. -/
lemma mapped_kernelSequence_shortExact_iff_kernelComparison_isIso :
    ((ShortComplex.kernelSequence P.f).map F).ShortExact ↔
      IsIso (kernelComparison P.f F) := by
  rw [mapped_kernelSequence_shortExact_iff,
    kernelComparison_isIso_iff_mapped_inclusion_mono]

/-- The native kernel sequence of the epic comparison is the actual coefficient defect row. -/
lemma comparison_kernelSequence_shortExact :
    (ShortComplex.kernelSequence (kernelComparison P.f F)).ShortExact := by
  letI := kernelComparison_epi P F
  exact ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact _)
    inferInstance (by change Epi (kernelComparison P.f F); infer_instance)

end CategoryTheory.ProjectivePresentation
