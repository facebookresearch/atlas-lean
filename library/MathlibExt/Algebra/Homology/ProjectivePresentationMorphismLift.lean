/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Lifting quotient maps to projective presentations

A projective middle source object lifts a quotient-object map through the
epic target quotient. The target kernel property then supplies the first
component. Two resulting presentation maps with the same quotient component
differ by one map from the source middle object to the target first object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D] (S T : ShortComplex D)

/-- An actual quotient map lifts to a full presentation map by projectivity and kernel
universality. -/
def projectivePresentationMapLift [Projective S.X₂] (hT : T.ShortExact)
    (q : S.X₃ ⟶ T.X₃) : S ⟶ T := by
  letI : Epi T.g := hT.epi_g
  letI : Mono T.f := hT.mono_f
  let a₂ := Projective.factorThru (S.g ≫ q) T.g
  have hg : a₂ ≫ T.g = S.g ≫ q := Projective.factorThru_comp (S.g ≫ q) T.g
  let t := KernelFork.ofι (S.f ≫ a₂) (by
    rw [Category.assoc, hg, ← Category.assoc, S.zero, zero_comp])
  let a₁ := hT.exact.fIsKernel.lift t
  refine ⟨a₁, a₂, q, ?_, hg⟩
  exact hT.exact.fIsKernel.fac t WalkingParallelPair.zero

/-- The constructed presentation map retains the original quotient-object map. -/
@[simp]
theorem projectivePresentationMapLift_τ₃ [Projective S.X₂] (hT : T.ShortExact)
    (q : S.X₃ ⟶ T.X₃) : (S.projectivePresentationMapLift T hT q).τ₃ = q := rfl

/-- Presentation maps agreeing on the quotient differ by the same middle-to-first correction. -/
theorem presentationMaps_same_quotient_difference (hT : T.ShortExact)
    (s t : S ⟶ T) (h₃ : s.τ₃ = t.τ₃) :
    ∃ a : S.X₂ ⟶ T.X₁,
      a ≫ T.f = s.τ₂ - t.τ₂ ∧ S.f ≫ a = s.τ₁ - t.τ₁ := by
  letI : Mono T.f := hT.mono_f
  have hd : (s.τ₂ - t.τ₂) ≫ T.g = 0 := by
    rw [Preadditive.sub_comp, s.comm₂₃, t.comm₂₃, h₃, sub_self]
  let f := KernelFork.ofι (s.τ₂ - t.τ₂) hd
  let a := hT.exact.fIsKernel.lift f
  have ha : a ≫ T.f = s.τ₂ - t.τ₂ :=
    hT.exact.fIsKernel.fac f WalkingParallelPair.zero
  refine ⟨a, ha, ?_⟩
  apply (cancel_mono T.f).1
  rw [Category.assoc, ha, Preadditive.comp_sub,
    Preadditive.sub_comp, s.comm₁₂, t.comm₁₂]

end CategoryTheory.ShortComplex
