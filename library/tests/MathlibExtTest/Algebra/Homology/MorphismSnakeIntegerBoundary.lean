/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeComponentCharts
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Tactic

/-!
# A nonzero integral Snake boundary in a nonsplit row

The cokernel sequence of doubling on the integers is short exact and has no
linear section. Doubling on its two integer terms, together with zero on its
cokernel, is an actual row endomorphism. A kernel representative of the cokernel
unit has connecting image equal to that same nonzero cokernel class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.MorphismSnakeIntegerBoundary

abbrev integerModule : ModuleCat ℤ := ModuleCat.of ℤ ℤ

def integerDouble : integerModule ⟶ integerModule := (2 : ℤ) • 𝟙 integerModule

/-- The integer doubling operator has its actual scalar value on every vector. -/
lemma integerDouble_apply (x : ℤ) : integerDouble x = 2 * x := by
  simp only [integerDouble, ModuleCat.hom_zsmul, ModuleCat.hom_id,
    LinearMap.zsmul_apply, LinearMap.id_apply, zsmul_eq_mul]

/-- Doubling is injective on the integers. -/
instance integerDouble_mono : Mono integerDouble := by
  apply (ModuleCat.mono_iff_injective integerDouble).2
  intro x y h
  rw [integerDouble_apply, integerDouble_apply] at h
  omega

abbrev integerRow : ShortComplex (ModuleCat ℤ) := cokernelSequence integerDouble

/-- The native integer cokernel sequence is short exact. -/
theorem integerRow_shortExact : integerRow.ShortExact where
  exact := cokernelSequence_exact integerDouble
  mono_f := inferInstanceAs (Mono integerDouble)
  epi_g := inferInstanceAs (Epi (cokernel.π integerDouble))

abbrev integerProjection : integerModule ⟶ cokernel integerDouble :=
  cokernel.π integerDouble

/-- The cokernel class of the integer unit is nonzero. -/
theorem integerProjection_one_ne_zero : integerProjection (1 : ℤ) ≠ 0 := by
  have hquot : (Submodule.Quotient.mk (1 : ℤ) :
      ℤ ⧸ LinearMap.range integerDouble.hom) ≠ 0 := by
    intro h
    have hmem : (1 : ℤ) ∈ LinearMap.range integerDouble.hom :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range integerDouble.hom)).1 h
    obtain ⟨n, hn⟩ := hmem
    have he : (2 : ℤ) * n = 1 :=
      (integerDouble_apply n).symm.trans hn
    omega
  intro h
  have hp := ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom_apply
    integerDouble (1 : ℤ)
  change (ModuleCat.cokernelIsoRangeQuotient integerDouble).hom
      (integerProjection (1 : ℤ)) = Submodule.Quotient.mk (1 : ℤ) at hp
  rw [h, map_zero] at hp
  exact hquot hp.symm

/-- Doubling on the two integer terms and zero on the cokernel gives a row morphism. -/
def integerRowEndomorphism : integerRow ⟶ integerRow where
  τ₁ := integerDouble
  τ₂ := integerDouble
  τ₃ := 0
  comm₁₂ := rfl
  comm₂₃ := (cokernel.condition integerDouble).trans ((Limits.comp_zero _).symm)

/-- The right-component coefficient map is exactly zero. -/
@[simp] theorem integerRowEndomorphism_τ₃ : integerRowEndomorphism.τ₃ = 0 := rfl

/-- The unit projection lifts to the actual kernel of the right coefficient map. -/
def integerKernelWitness : integerModule ⟶ kernel integerRowEndomorphism.τ₃ :=
  kernel.lift integerRowEndomorphism.τ₃ integerProjection
    (by rw [integerRowEndomorphism_τ₃, Limits.comp_zero])

/-- The kernel witness retains the original nonzero cokernel projection. -/
@[reassoc] theorem integerKernelWitness_ι :
    integerKernelWitness ≫ kernel.ι integerRowEndomorphism.τ₃ = integerProjection :=
  kernel.lift_ι _ _ _

/-- The canonical connecting map for the actual integer row endomorphism. -/
def integerBoundary : kernel integerRowEndomorphism.τ₃ ⟶
    cokernel integerRowEndomorphism.τ₁ := by
  let hrow := integerRow_shortExact
  letI := hrow.epi_g
  letI := hrow.mono_f
  exact morphismSnakeCanonicalδ integerRowEndomorphism hrow.exact hrow.exact

/-- The actual compatible unit lifts compute the nonzero integral boundary. -/
@[reassoc] theorem integerKernelWitness_boundary :
    integerKernelWitness ≫ integerBoundary = integerProjection := by
  let hrow := integerRow_shortExact
  letI := hrow.epi_g
  letI := hrow.mono_f
  have h₂ : (𝟙 integerModule) ≫ integerRow.g =
      integerKernelWitness ≫ kernel.ι integerRowEndomorphism.τ₃ := by
    change (𝟙 integerModule) ≫ integerProjection =
      integerKernelWitness ≫ kernel.ι integerRowEndomorphism.τ₃
    simp only [Category.id_comp, integerKernelWitness_ι]
  have h₁ : (𝟙 integerModule) ≫ integerRow.f =
      (𝟙 integerModule) ≫ integerRowEndomorphism.τ₂ := rfl
  simpa only [integerBoundary, Category.id_comp] using
    (morphismSnakeCanonicalδ_eq integerRowEndomorphism hrow.exact hrow.exact
      integerKernelWitness (𝟙 integerModule) (𝟙 integerModule) h₂ h₁)

/-- The boundary image of the chosen actual kernel point is the nonzero unit class. -/
theorem integerBoundary_detected :
    integerBoundary (integerKernelWitness (1 : ℤ)) = integerProjection (1 : ℤ) ∧
      integerProjection (1 : ℤ) ≠ 0 := by
  constructor
  · exact congrArg (fun a : integerModule ⟶ cokernel integerDouble => a (1 : ℤ))
      integerKernelWitness_boundary
  · exact integerProjection_one_ne_zero

/-- The actual chosen kernel point is nonzero. -/
theorem integerKernelWitness_one_ne_zero : integerKernelWitness (1 : ℤ) ≠ 0 := by
  intro h
  have hd := integerBoundary_detected.1
  rw [h, map_zero] at hd
  exact integerProjection_one_ne_zero hd.symm

/-- The integer cokernel is annihilated by doubling. -/
theorem integerCokernel_two_eq_zero :
    (2 : ℤ) • 𝟙 (cokernel integerDouble) = 0 := by
  apply (cancel_epi integerProjection).1
  have hz : (2 : ℤ) • integerProjection = 0 := by
    simpa only [integerDouble, Preadditive.zsmul_comp, Category.id_comp] using
      cokernel.condition integerDouble
  simpa only [Preadditive.comp_zsmul, Category.comp_id, Limits.comp_zero] using hz

/-- The native short exact integer row has no linear section. -/
theorem integerRow_no_section :
    ¬ ∃ s : cokernel integerDouble ⟶ integerModule,
      s ≫ integerProjection = 𝟙 (cokernel integerDouble) := by
  rintro ⟨s, hs⟩
  have hsd : s ≫ integerDouble = 0 := by
    have h := congrArg (fun a : cokernel integerDouble ⟶ cokernel integerDouble => a ≫ s)
      integerCokernel_two_eq_zero
    simpa only [integerDouble, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id, Limits.zero_comp] using h
  have hs0 : s = 0 := by
    apply (cancel_mono integerDouble).1
    simpa only [Limits.zero_comp] using hsd
  rw [hs0, Limits.zero_comp] at hs
  have hq : integerProjection = 0 := by
    calc
      integerProjection = integerProjection ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = 0 := by rw [hs.symm, Limits.comp_zero]
  apply integerProjection_one_ne_zero
  simpa only [ModuleCat.hom_zero, LinearMap.zero_apply] using
    congrArg (fun a : integerModule ⟶ cokernel integerDouble => a (1 : ℤ)) hq

end MathlibExtTest.MorphismSnakeIntegerBoundary
