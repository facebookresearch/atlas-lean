/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# A nonzero scalar-extension kernel class from ℤ to ℤ/9

The original multiplication-by-3 map on ℤ is monic. Extension to ℤ/9
sends it to a map with a nonzero kernel class 3 ⊗ 1. The native tensor
right-unit chart proves nonzeroness, while the original tensor balance
proves annihilation. Restriction of scalars retains the actual class and
map. No flatness or expected kernel-comparison isomorphism is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace IntegerToModNineKernelComparisonLoss

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped TensorProduct ModuleCat.ChangeOfRings

/-- The original coefficient homomorphism is the canonical integer cast
σ : ℤ →+* ZMod 9. Extension along σ is the native module tensor functor. -/
abbrev σ : ℤ →+* ZMod 9 := Int.castRingHom (ZMod 9)

local instance : (ModuleCat.extendScalars σ).Additive where
  map_add {X Y} {g h} := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    simp only [ModuleCat.ExtendScalars.map_tmul, ModuleCat.hom_add,
      LinearMap.add_apply, TensorProduct.tmul_add]

/-- The original module is the regular integer module. Its scalar map
below has no nonzero kernel before extending coefficients. -/
abbrev Z : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- The original map f : Z ⟶ Z is multiplication by 3 as an integer
linear map. Its source and target are retained when coefficients change. -/
def f : Z ⟶ Z := (3 : ℤ) • 𝟙 Z

/-- The original scalar map sends x : ℤ to 3x. This is the literal
underlying map, not a replacement diagonal with an assumed square. -/
lemma f_apply (x : ℤ) : f x = 3 * x := by
  change (3 : ℤ) • x = 3 * x
  exact smul_eq_mul _ _

/-- The original multiplication-by-3 map is monic because multiplication
by the nonzero integer 3 is injective. No property of its scalar extension
is part of this proof. -/
instance original_mono : Mono f := by
  apply (ModuleCat.mono_iff_injective f).mpr
  intro x y h
  rw [f_apply, f_apply] at h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h

/-- The extended original module E is the native σ-extension of Z.
It is ZMod 9 tensored over ℤ with ℤ, with its native ZMod 9 action. -/
abbrev E : ModuleCat (ZMod 9) := (ModuleCat.extendScalars σ).obj Z

/-- The native tensor right-unit chart sends E to the regular ZMod 9
module. Its actual value on s ⊗ n is n • s; the chart is an existing
heterobasic tensor unit, not an assumed model equivalence. -/
def chart : E ≃ₗ[ZMod 9] ZMod 9 := by
  letI : Algebra ℤ (ZMod 9) := σ.toAlgebra
  exact AlgebraTensorModule.rid ℤ (ZMod 9) (ZMod 9)

/-- The original extended kernel witness is the actual tensor class
k = 3 ⊗ 1 in E. It is formed before any kernel comparison is considered. -/
def k : E := (3 : ZMod 9) ⊗ₜ[ℤ,σ] (1 : ℤ)

/-- The native right-unit chart reads the original witness k as the
nonzero residue 3 in ZMod 9. This fixes the exact tensor and coefficient map. -/
lemma chart_k : chart k = 3 := by
  simp only [chart, k, AlgebraTensorModule.rid_tmul, one_smul]

/-- The witness k is nonzero because its value under the native linear
chart is the actual nonzero residue class 3. The characteristic is earned
from the original tensor right-unit formula. -/
lemma k_ne_zero : k ≠ 0 := by
  intro h
  have hv := congrArg chart h
  rw [chart_k, map_zero] at hv
  exact (by decide : (3 : ZMod 9) ≠ 0) hv

/-- The extended original map kills k: its tensor value is 3 ⊗ 3,
which balances to 9 ⊗ 1 = 0. Equivalently the native right-unit chart
reads the value as 3 • 3 = 0 in ZMod 9. -/
lemma extended_f_k_zero : (ModuleCat.extendScalars σ).map f k = 0 := by
  apply chart.injective
  rw [map_zero]
  change chart ((ModuleCat.extendScalars σ).map f
    ((3 : ZMod 9) ⊗ₜ[ℤ,σ] (1 : ℤ))) = 0
  rw [ModuleCat.ExtendScalars.map_tmul, f_apply]
  simp only [chart, AlgebraTensorModule.rid_tmul, mul_one]
  change (3 : ℤ) • (3 : ZMod 9) = 0
  decide

/-- The actual scalar extension of the original monic f is not monic.
Its native underlying map kills the original nonzero tensor k, so its
failure is visible without an expected exactness or comparison hypothesis. -/
lemma extended_f_not_mono : ¬ Mono ((ModuleCat.extendScalars σ).map f) := by
  intro h
  have hinj := (ModuleCat.mono_iff_injective ((ModuleCat.extendScalars σ).map f)).mp h
  apply k_ne_zero
  apply hinj
  rw [extended_f_k_zero, map_zero]

/-- The actual target kernel contains the original nonzero tensor class
k. The native kernel-to-submodule chart supplies its categorical element;
the membership proof is exactly extended_f_k_zero. -/
def kernelClass : kernel ((ModuleCat.extendScalars σ).map f) :=
  (ModuleCat.kernelIsoKer ((ModuleCat.extendScalars σ).map f)).inv
    ⟨k, extended_f_k_zero⟩

/-- The original target kernel inclusion reads kernelClass as k.
This is the native kernel-chart inclusion characteristic, preserving
the exact nonzero tensor value used to detect scalar-extension loss. -/
lemma kernelClass_ι :
    kernel.ι ((ModuleCat.extendScalars σ).map f) kernelClass = k := by
  have h := congrArg (fun g => g ⟨k, extended_f_k_zero⟩)
    (ModuleCat.kernelIsoKer_inv_kernel_ι ((ModuleCat.extendScalars σ).map f))
  simpa only [kernelClass, ModuleCat.comp_apply] using h

/-- The target categorical kernel class is nonzero because its original
inclusion is the nonzero tensor k. This identifies a genuine kernel
class before any comparison map is tested for surjectivity. -/
lemma kernelClass_ne_zero : kernelClass ≠ 0 := by
  intro h
  apply k_ne_zero
  rw [← kernelClass_ι, h, map_zero]

/-- The original kernel of the monic integer map f is zero. Mapping its
identity through the additive native extension functor shows that the
extended original kernel is also zero; this uses no exactness of extension. -/
lemma extended_original_kernel_isZero :
    IsZero ((ModuleCat.extendScalars σ).obj (kernel f)) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  have h : (𝟙 (kernel f) : kernel f ⟶ kernel f) = 0 :=
    (IsZero.iff_id_eq_zero _).mp (isZero_kernel_of_mono f)
  have hm := congrArg (fun g => (ModuleCat.extendScalars σ).map g) h
  simpa only [Functor.map_id, Functor.map_zero] using hm

/-- The actual native kernel comparison from the extended original
kernel to the kernel of extended f is zero. Its source is the actual
zero object proved above, whereas the target contains kernelClass. -/
lemma kernelComparison_eq_zero :
    kernelComparison f (ModuleCat.extendScalars σ) = 0 :=
  extended_original_kernel_isZero.eq_zero_of_src _

/-- The native kernel comparison is not epi: it is the actual zero map
and its target contains the nonzero kernelClass. Thus scalar extension
fails this particular kernel comparison without any assumed flatness failure. -/
lemma kernelComparison_not_epi :
    ¬ Epi (kernelComparison f (ModuleCat.extendScalars σ)) := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective
    (kernelComparison f (ModuleCat.extendScalars σ))).mp h kernelClass
  apply kernelClass_ne_zero
  rw [kernelComparison_eq_zero] at hx
  exact hx.symm

/-- Extension along the actual integer cast to ZMod 9 does not preserve
the particular kernel of multiplication by 3. Native preservation would
make the actual kernel comparison an isomorphism, contradicting its
proven non-epi target class above. No flatness premise is supplied. -/
lemma extension_does_not_preserve_original_kernel :
    ¬ PreservesLimit (parallelPair f 0) (ModuleCat.extendScalars σ) := by
  intro h
  letI := h
  apply kernelComparison_not_epi
  infer_instance

end IntegerToModNineKernelComparisonLoss
