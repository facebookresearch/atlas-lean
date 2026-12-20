/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarTorsionActions
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.Algebra.Homology.ExactSequence

/-!
# The signed scalar-product torsion and quotient sequence

Specializing the native kernel-cokernel composition sequence to n·id and m·id
gives the exact six-term sequence for scalar torsion and scalar coinvariants.
The two middle charts use the actual equality with (n*m)·id. The connecting
map retains the native negative sign and its original kernel inclusion and
quotient projection characteristic.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (M : C) (n m : ℤ)
local notation "f" => n • 𝟙 M
local notation "g" => m • 𝟙 M
local notation "a" => (n * m) • 𝟙 M

/-- The actual scalar composite is multiplication by the ordered product. -/
theorem scalarProduct_comp : f ≫ g = a := by
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id, smul_smul]

/-- The first scalar-product kernel map retains the original identity and second scalar. -/
def scalarProductKernelFirst : kernel f ⟶ kernel a :=
  kernel.map f a (𝟙 M) g (by rw [Category.id_comp, scalarProduct_comp])

/-- The second scalar-product kernel map retains the first scalar and original identity. -/
def scalarProductKernelSecond : kernel a ⟶ kernel g :=
  kernel.map a g f (𝟙 M) (by rw [Category.comp_id, scalarProduct_comp])

/-- The signed scalar connecting map is the native composition connecting morphism. -/
abbrev scalarProductConnecting : kernel g ⟶ cokernel f :=
  kernelCokernelCompSequence.δ f g

/-- The first scalar quotient map retains the original second-scalar projection value. -/
def scalarProductCokernelFirst : cokernel f ⟶ cokernel a :=
  cokernel.map f a (𝟙 M) g (by rw [Category.id_comp, scalarProduct_comp])

/-- The second scalar quotient map retains the original first-scalar and identity value. -/
def scalarProductCokernelSecond : cokernel a ⟶ cokernel g :=
  cokernel.map a g f (𝟙 M) (by rw [Category.comp_id, scalarProduct_comp])

/-- The complete scalar-product sequence uses the actual torsion and coinvariant objects. -/
def scalarProductDefectSequence : ComposableArrows C 5 :=
  .mk₅ (scalarProductKernelFirst M n m) (scalarProductKernelSecond M n m)
    (scalarProductConnecting M n m) (scalarProductCokernelFirst M n m)
    (scalarProductCokernelSecond M n m)

/-- The canonical middle-kernel chart is the native chart of the actual scalar equality. -/
def scalarProductKernelIso : kernel (f ≫ g) ≅ kernel a :=
  kernelIsoOfEq (scalarProduct_comp M n m)

/-- The canonical middle-cokernel chart is the native chart of the actual scalar equality. -/
def scalarProductCokernelIso : cokernel (f ≫ g) ≅ cokernel a :=
  cokernelIsoOfEq (scalarProduct_comp M n m)

/-- All five scalar-product arrows agree with the native signed composition sequence. -/
def scalarProductDefectSequenceIso :
    kernelCokernelCompSequence f g ≅ scalarProductDefectSequence M n m :=
  ComposableArrows.isoMk₅ (Iso.refl _) (scalarProductKernelIso M n m) (Iso.refl _)
    (Iso.refl _) (scalarProductCokernelIso M n m) (Iso.refl _)
    (by
      apply (cancel_mono (kernel.ι a)).1
      simp only [scalarProductDefectSequence, kernelCokernelCompSequence,
        scalarProductKernelFirst, scalarProductKernelIso, Category.assoc,
        kernelIsoOfEq_hom_comp_ι, kernel.map, kernel.lift_ι,
        Category.id_comp, Category.comp_id])
    (by
      apply (cancel_mono (kernel.ι g)).1
      simp only [scalarProductDefectSequence, kernelCokernelCompSequence,
        scalarProductKernelSecond, scalarProductKernelIso, Category.assoc,
        kernel.map, kernel.lift_ι, kernelIsoOfEq_hom_comp_ι,
        kernelIsoOfEq_hom_comp_ι_assoc, Category.id_comp, Category.comp_id])
    (by
      simp only [scalarProductDefectSequence, kernelCokernelCompSequence,
        Category.id_comp, Category.comp_id])
    (by
      apply (cancel_epi (cokernel.π f)).1
      simp only [scalarProductDefectSequence, kernelCokernelCompSequence,
        scalarProductCokernelFirst, scalarProductCokernelIso, Category.assoc,
        cokernel.map, cokernel.π_desc, π_comp_cokernelIsoOfEq_hom,
        Category.id_comp, Category.comp_id])
    (by
      apply (cancel_epi (cokernel.π (f ≫ g))).1
      simp only [scalarProductDefectSequence, kernelCokernelCompSequence,
        scalarProductCokernelSecond, scalarProductCokernelIso, Category.assoc,
        cokernel.map, cokernel.π_desc, π_comp_cokernelIsoOfEq_hom,
        π_comp_cokernelIsoOfEq_hom_assoc, Category.id_comp, Category.comp_id])

/-- The scalar-product torsion and quotient sequence is exact with the native sign. -/
theorem scalarProductDefectSequence_exact : (scalarProductDefectSequence M n m).Exact :=
  ComposableArrows.exact_of_iso (scalarProductDefectSequenceIso M n m)
    (kernelCokernelCompSequence_exact f g)

/-- The signed connecting map has the native negative projection characteristic. -/
theorem scalarProductConnecting_eq :
    scalarProductConnecting M n m = -kernel.ι g ≫ cokernel.π f :=
  kernelCokernelCompSequence.δ_fac f g

/-- The first kernel arrow retains the original kernel inclusion. -/
@[reassoc] theorem scalarProductKernelFirst_ι :
    scalarProductKernelFirst M n m ≫ kernel.ι a = kernel.ι f := by
  simp only [scalarProductKernelFirst, kernel.map, kernel.lift_ι, Category.comp_id]

/-- The second kernel arrow retains the first scalar before the original inclusion. -/
@[reassoc] theorem scalarProductKernelSecond_ι :
    scalarProductKernelSecond M n m ≫ kernel.ι g = kernel.ι a ≫ f := by
  simp only [scalarProductKernelSecond, kernel.map, kernel.lift_ι]

/-- The first quotient arrow retains the second scalar on every original projection. -/
@[reassoc] theorem scalarProductCokernelFirst_π :
    cokernel.π f ≫ scalarProductCokernelFirst M n m = g ≫ cokernel.π a := by
  simp only [scalarProductCokernelFirst, cokernel.map, cokernel.π_desc]

/-- The second quotient arrow retains the original first-scalar projection value. -/
@[reassoc] theorem scalarProductCokernelSecond_π :
    cokernel.π a ≫ scalarProductCokernelSecond M n m = f ≫ cokernel.π g := by
  simp only [scalarProductCokernelSecond, cokernel.map, cokernel.π_desc, Category.id_comp]

end CategoryTheory.ShortComplex
