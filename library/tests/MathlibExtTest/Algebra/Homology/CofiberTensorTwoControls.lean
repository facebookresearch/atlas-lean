/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.CofiberIntegerTwoControls
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.Abel

/-!
# A nonflat tensor coefficient creates cofiber homology

Tensoring integer doubling with \(\mathbb Z/2\) gives the zero map on a
nonzero tensor module. The cofiber of the resulting degree-zero single
map has a concrete nonzero degree-one class, although the original
integer cofiber has zero degree-one homology. Its target inclusion now
has a chain retraction. The actual kernel endpoint, not a preservation
assumption, detects this change.
-/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex
open MathlibExtTest.CofiberIntegerTwoControls

namespace MathlibExtTest.CofiberTensorTwoControls

/-- The tensor coefficient is the residue module over the integers. -/
abbrev T : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)

/-- The coefficient functor is right tensor by the nonflat residue module. -/
abbrev H : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := tensorRight T

/-- The concrete tensor point used to detect nonzero source and kernel objects. -/
def oneTensor : H.obj Z := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)

/-- The tensor point is nonzero because left-unit multiplication sends it to one. -/
lemma oneTensor_ne_zero : oneTensor ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
  have hz : (1 : ZMod 2) = 0 := by
    simpa only [oneTensor, TensorProduct.lid_tmul, one_smul, map_zero] using h'
  exact (by decide : (1 : ZMod 2) ≠ 0) hz

private lemma tensor_double_zero (M : ModuleCat.{0} ℤ) (t : M ⊗[ℤ] ZMod 2) :
    t + t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
      have h : ∀ z : ZMod 2, z + z = 0 := by decide
      rw [← TensorProduct.tmul_add, h y, TensorProduct.tmul_zero]
  | add x y hx hy =>
      calc
        (x + y) + (x + y) = (x + x) + (y + y) := by abel
        _ = 0 := by rw [hx, hy, zero_add]

/-- Tensor coefficients annihilate doubling on every tensor module. -/
lemma tensor_double_identity_zero (M : ModuleCat.{0} ℤ) :
    (𝟙 (H.obj M) + 𝟙 (H.obj M) : H.obj M ⟶ H.obj M) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change t + t = 0
  exact tensor_double_zero M t

/-- The actual image of the integer doubling morphism is zero. -/
lemma mapped_doubling_zero : H.map doubling = 0 := by
  rw [doubling, Functor.map_add, Functor.map_id]
  exact tensor_double_identity_zero Z

/-- The coefficient source is a nonzero module, not a degenerate zero fixture. -/
lemma coefficient_source_not_isZero : ¬ IsZero (H.obj Z) := by
  intro h
  have hi : (𝟙 (H.obj Z) : H.obj Z ⟶ H.obj Z) = 0 := h.eq_of_src _ _
  have h' := congrArg (fun f : H.obj Z ⟶ H.obj Z => f oneTensor) hi
  change oneTensor = 0 at h'
  exact oneTensor_ne_zero h'

/-- The original monic doubling morphism loses monicity under tensor coefficients. -/
lemma mapped_doubling_not_mono : ¬ Mono (H.map doubling) := by
  intro h
  letI := h
  have hi : (𝟙 (H.obj Z) : H.obj Z ⟶ H.obj Z) = 0 :=
    (cancel_mono (H.map doubling)).1 (by rw [mapped_doubling_zero]; simp)
  have h' := congrArg (fun f : H.obj Z ⟶ H.obj Z => f oneTensor) hi
  change oneTensor = 0 at h'
  exact oneTensor_ne_zero h'

/-- The single chain map is formed from the actual coefficient image of doubling. -/
def coefficientSingle :
    (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (H.obj Z) ⟶
      (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (H.obj Z) :=
  (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).map (H.map doubling)

/-- The coefficient single-chain map is zero, by the computed primitive coefficient map. -/
lemma coefficientSingle_zero : coefficientSingle = 0 := by
  rw [coefficientSingle, mapped_doubling_zero, Functor.map_zero]

/-- Kernel inclusion is invertible for the actual zero coefficient morphism. -/
instance coefficient_kernelInclusion_isIso : IsIso (kernel.ι (H.map doubling)) := by
  rw [mapped_doubling_zero]
  infer_instance

/-- The concrete tensor point has a canonical representative in the coefficient kernel. -/
def kernelOne : kernel (H.map doubling) := inv (kernel.ι (H.map doubling)) oneTensor

/-- Kernel inclusion sends the selected representative back to the tensor point. -/
lemma kernelInclusion_kernelOne : kernel.ι (H.map doubling) kernelOne = oneTensor := by
  have h : inv (kernel.ι (H.map doubling)) ≫ kernel.ι (H.map doubling) = 𝟙 _ :=
    IsIso.inv_hom_id _
  change (inv (kernel.ι (H.map doubling)) ≫ kernel.ι (H.map doubling)) oneTensor = oneTensor
  rw [h]
  rfl

/-- The kernel endpoint carries a genuine nonzero element. -/
lemma kernelOne_ne_zero : kernelOne ≠ 0 := by
  intro h
  have h' := congrArg (kernel.ι (H.map doubling)) h
  rw [kernelInclusion_kernelOne, map_zero] at h'
  exact oneTensor_ne_zero h'

/-- The actual kernel endpoint is nonzero after coefficients. -/
lemma coefficient_kernel_not_isZero : ¬ IsZero (kernel (H.map doubling)) := by
  intro h
  have hi : (𝟙 (kernel (H.map doubling)) : kernel (H.map doubling) ⟶ _) = 0 :=
    h.eq_of_src _ _
  have h' := congrArg (fun f : kernel (H.map doubling) ⟶ kernel (H.map doubling) =>
    f kernelOne) hi
  change kernelOne = 0 at h'
  exact kernelOne_ne_zero h'

/-- Tensor coefficients create nonzero degree-one cofiber homology. -/
lemma coefficient_cofiber_homology_one_not_isZero :
    ¬ IsZero ((homotopyCofiber coefficientSingle).homology 1) :=
  cofiberSingle_not_isZero_one_of_kernel (H.map doubling) coefficient_kernel_not_isZero

/-- The kernel chart gives a concrete class in coefficient cofiber homology. -/
def coefficientOneClass : (homotopyCofiber coefficientSingle).homology 1 :=
  (cofiberSingleHomologyKernelIso (H.map doubling)).inv kernelOne

/-- The constructed class maps to the nonzero coefficient kernel point. -/
lemma coefficientOneClass_kernelChart :
    (cofiberSingleHomologyKernelIso (H.map doubling)).hom coefficientOneClass = kernelOne := by
  have h := (cofiberSingleHomologyKernelIso (H.map doubling)).inv_hom_id
  change ((cofiberSingleHomologyKernelIso (H.map doubling)).inv ≫
    (cofiberSingleHomologyKernelIso (H.map doubling)).hom) kernelOne = kernelOne
  rw [h]
  rfl

/-- The new degree-one class is nonzero, not merely an assertion of object nonvanishing. -/
lemma coefficientOneClass_ne_zero : coefficientOneClass ≠ 0 := by
  intro h
  have h' := congrArg (cofiberSingleHomologyKernelIso (H.map doubling)).hom h
  rw [coefficientOneClass_kernelChart, map_zero] at h'
  exact kernelOne_ne_zero h'

/-- The zero coefficient chain map admits the explicit cofiber target retraction. -/
def coefficientRetraction :
    homotopyCofiber coefficientSingle ⟶
      (single (ModuleCat.{0} ℤ) (ComplexShape.down ℤ) 0).obj (H.obj Z) :=
  homotopyCofiber.desc coefficientSingle (𝟙 _)
    (Homotopy.ofEq (by rw [coefficientSingle_zero, zero_comp]))

/-- The coefficient target inclusion really retracts after the primitive map is killed. -/
lemma coefficientRetraction_fac :
    cofiberInr coefficientSingle ≫ coefficientRetraction = 𝟙 _ := by
  simp only [cofiberInr, coefficientRetraction, homotopyCofiber.inr_desc]

/-- The experiment distinguishes the original and coefficient cofiber homology objects. -/
lemma original_zero_coefficient_nonzero :
    IsZero ((homotopyCofiber singleDoubling).homology 1) ∧
      ¬ IsZero ((homotopyCofiber coefficientSingle).homology 1) :=
  ⟨cofiber_homology_one_isZero, coefficient_cofiber_homology_one_not_isZero⟩

/-- The coefficient cofiber row is short exact despite this nonflat change of homology. -/
lemma coefficient_cofiber_row_shortExact :
    (cofiberHomologyKernelCokernelRow coefficientSingle 1).ShortExact :=
  cofiberHomologyKernelCokernelRow_shortExact coefficientSingle 1

/-- The coefficient cofiber sequence splits by the computed target retraction. -/
def coefficientSequenceSplitting : (cofiberSequence coefficientSingle).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction (cofiberSequence coefficientSingle)
    (cofiberSequence_shortExact coefficientSingle).exact coefficientRetraction
    coefficientRetraction_fac (cofiberSequence_shortExact coefficientSingle).epi_g

end MathlibExtTest.CofiberTensorTwoControls
