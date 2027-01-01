/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.CokernelCompositionTensorLoss
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The actual mapped integral cokernel rows under nonflat tensor coefficients

Tensor-left by `ZMod 2` is a native left adjoint, so it preserves the three
specified cokernels. The earned coefficient comparisons identify the actual
mapped original rows with the native image rows. The original two ordered rows
are short exact. Their coefficient images have different short-exactness
behavior, and the original monomorphic second map loses monicity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CokernelCompositionTensorComparison

open CategoryTheory CategoryTheory.Limits
open CokernelCompositionIntegralOrder CokernelCompositionTensorLoss

/-- The original first integer map is monomorphic by actual coordinate cancellation. -/
instance f_mono_for_tensor_comparison : Mono f := by
  constructor
  intro T u v huv
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  have he := congrArg (fun a : T ⟶ M => a.hom t) huv
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change 2 * (u.hom t).1 = 2 * (v.hom t).1 at h₁
  change (u.hom t).2 = (v.hom t).2 at h₂
  apply Prod.ext <;> omega

/-- The actual tensor-left adjunction preserves each displayed native cokernel pair. -/
lemma tensorLeft_preserves_cokernel {A B : C} (u : A ⟶ B) :
    PreservesColimit (parallelPair u 0) H := by
  dsimp [H]
  infer_instance

/-- The actual tensor image of the original forward row has its earned native coefficient comparison. -/
def original_tensor_forward_comparison :
    (cokernelCompShortComplex f g).map H ≅ cokernelCompShortComplex (H.map f) (H.map g) := by
  letI := tensorLeft_preserves_cokernel f
  letI := tensorLeft_preserves_cokernel g
  letI := tensorLeft_preserves_cokernel (f ≫ g)
  exact cokernelCompCoefficientIso H f g

/-- The same actual tensor functor gives the earned comparison of the reversed original row. -/
def original_tensor_reverse_comparison :
    (cokernelCompShortComplex g f).map H ≅ cokernelCompShortComplex (H.map g) (H.map f) := by
  letI := tensorLeft_preserves_cokernel g
  letI := tensorLeft_preserves_cokernel f
  letI := tensorLeft_preserves_cokernel (g ≫ f)
  exact cokernelCompCoefficientIso H g f

/-- The reversed original integer row is short exact before applying coefficients. -/
theorem original_reverse_row_shortExact : (cokernelCompShortComplex g f).ShortExact :=
  cokernelCompShortComplex_shortExact g f

/-- The actual mapped original forward row loses short exactness under tensor coefficients. -/
theorem original_tensor_forward_not_shortExact :
    ¬ ((cokernelCompShortComplex f g).map H).ShortExact := by
  intro h
  exact mapped_forward_row_not_shortExact
    (ShortComplex.shortExact_of_iso original_tensor_forward_comparison h)

/-- The actual mapped reversed row is short exact under the same nonflat coefficient functor. -/
theorem original_tensor_reverse_shortExact :
    ((cokernelCompShortComplex g f).map H).ShortExact :=
  ShortComplex.shortExact_of_iso original_tensor_reverse_comparison.symm
    mapped_reverse_row_shortExact

/-- Original multiplication order, native cokernels and nonflat image-row behavior coexist. -/
theorem integral_nonflat_actual_native_rows :
    f ≫ g ≠ g ≫ f ∧
      ¬ Nonempty (cokernel (f ≫ g) ≅ cokernel (g ≫ f)) ∧
      (cokernelCompShortComplex f g).ShortExact ∧
      (cokernelCompShortComplex g f).ShortExact ∧
      ¬ Mono (H.map g) ∧
      ¬ ((cokernelCompShortComplex f g).map H).ShortExact ∧
      ((cokernelCompShortComplex g f).map H).ShortExact :=
  ⟨original_composites_ne, ordered_cokernels_not_iso, original_row_shortExact,
    original_reverse_row_shortExact, mapped_g_not_mono, original_tensor_forward_not_shortExact,
    original_tensor_reverse_shortExact⟩

end CokernelCompositionTensorComparison
