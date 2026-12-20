/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.MorphismSnakeComponentCharts

/-!
# Actual component-kernel and component-cokernel rows

The outer Snake rows can be written directly using the kernels and cokernels of
the three component maps. Their arrows are native kernel and cokernel maps of the
original row squares. The component comparison isomorphisms identify these rows
with the canonical outer rows in the category of short complexes, retaining
all inclusion and projection characteristics.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : ShortComplex C} (φ : S ⟶ T)

/-- The first component-kernel arrow comes from the original first row square. -/
abbrev morphismSnakeKernelFirst : kernel φ.τ₁ ⟶ kernel φ.τ₂ :=
  kernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂

/-- The second component-kernel arrow comes from the original second row square. -/
abbrev morphismSnakeKernelSecond : kernel φ.τ₂ ⟶ kernel φ.τ₃ :=
  kernel.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃

private theorem morphismSnakeKernelFirst_second :
    morphismSnakeKernelFirst φ ≫ morphismSnakeKernelSecond φ = 0 := by
  apply (cancel_mono (kernel.ι (φ.τ₃))).1
  have hs : kernel.ι φ.τ₁ ≫ S.f ≫ S.g = 0 := by
    rw [S.zero, Limits.comp_zero]
  simpa only [morphismSnakeKernelFirst, morphismSnakeKernelSecond, Category.assoc,
    kernel.map, kernel.lift_ι, kernel.lift_ι_assoc, Limits.zero_comp] using hs

/-- The actual component-kernel row of the original row morphism. -/
def morphismSnakeCanonicalKernelRow : ShortComplex C :=
  ShortComplex.mk (morphismSnakeKernelFirst φ) (morphismSnakeKernelSecond φ)
    (morphismSnakeKernelFirst_second φ)

/-- The first component-cokernel arrow comes from the original first row square. -/
abbrev morphismSnakeCokernelFirst : cokernel φ.τ₁ ⟶ cokernel φ.τ₂ :=
  cokernel.map φ.τ₁ φ.τ₂ S.f T.f φ.comm₁₂

/-- The second component-cokernel arrow comes from the original second row square. -/
abbrev morphismSnakeCokernelSecond : cokernel φ.τ₂ ⟶ cokernel φ.τ₃ :=
  cokernel.map φ.τ₂ φ.τ₃ S.g T.g φ.comm₂₃

private theorem morphismSnakeCokernelFirst_second :
    morphismSnakeCokernelFirst φ ≫ morphismSnakeCokernelSecond φ = 0 := by
  apply (cancel_epi (cokernel.π (φ.τ₁))).1
  have ht : T.f ≫ T.g ≫ cokernel.π φ.τ₃ = 0 := by
    rw [← Category.assoc, T.zero, Limits.zero_comp]
  simpa only [morphismSnakeCokernelFirst, morphismSnakeCokernelSecond, Category.assoc,
    cokernel.map, cokernel.π_desc, cokernel.π_desc_assoc, Limits.comp_zero] using ht

/-- The actual component-cokernel row of the original row morphism. -/
def morphismSnakeCanonicalCokernelRow : ShortComplex C :=
  ShortComplex.mk (morphismSnakeCokernelFirst φ) (morphismSnakeCokernelSecond φ)
    (morphismSnakeCokernelFirst_second φ)

/-- The first forward kernel chart preserves the actual component inclusion. -/
@[reassoc] theorem morphismSnakeKernelIso₁_hom_ι :
    (morphismSnakeKernelIso₁ φ).hom ≫ kernel.ι φ.τ₁ = (kernel.ι φ).τ₁ := by
  rw [← morphismSnakeKernelIso₁_inv_ι φ]
  simp only [Iso.hom_inv_id_assoc]

/-- The second forward kernel chart preserves the actual component inclusion. -/
@[reassoc] theorem morphismSnakeKernelIso₂_hom_ι :
    (morphismSnakeKernelIso₂ φ).hom ≫ kernel.ι φ.τ₂ = (kernel.ι φ).τ₂ := by
  rw [← morphismSnakeKernelIso₂_inv_ι φ]
  simp only [Iso.hom_inv_id_assoc]

/-- The third forward kernel chart preserves the actual component inclusion. -/
@[reassoc] theorem morphismSnakeKernelIso₃_hom_ι :
    (morphismSnakeKernelIso₃ φ).hom ≫ kernel.ι φ.τ₃ = (kernel.ι φ).τ₃ := by
  rw [← morphismSnakeKernelIso₃_inv_ι φ]
  simp only [Iso.hom_inv_id_assoc]

/-- The first component-kernel square is the original kernel-row inclusion square. -/
@[reassoc] theorem morphismSnakeKernelIso_first :
    (morphismSnakeKernelIso₁ φ).hom ≫ morphismSnakeKernelFirst φ =
      (kernel φ).f ≫ (morphismSnakeKernelIso₂ φ).hom := by
  apply (cancel_mono (kernel.ι (φ.τ₂))).1
  simpa only [Category.assoc, morphismSnakeKernelFirst, kernel.map, kernel.lift_ι,
    morphismSnakeKernelIso₁_hom_ι_assoc, morphismSnakeKernelIso₂_hom_ι] using
      (kernel.ι φ).comm₁₂

/-- The second component-kernel square is the original kernel-row inclusion square. -/
@[reassoc] theorem morphismSnakeKernelIso_second :
    (morphismSnakeKernelIso₂ φ).hom ≫ morphismSnakeKernelSecond φ =
      (kernel φ).g ≫ (morphismSnakeKernelIso₃ φ).hom := by
  apply (cancel_mono (kernel.ι (φ.τ₃))).1
  simpa only [Category.assoc, morphismSnakeKernelSecond, kernel.map, kernel.lift_ι,
    morphismSnakeKernelIso₂_hom_ι_assoc, morphismSnakeKernelIso₃_hom_ι] using
      (kernel.ι φ).comm₂₃

/-- The first component-cokernel square is the original cokernel-row projection square. -/
@[reassoc] theorem morphismSnakeCokernelIso_first :
    (morphismSnakeCokernelIso₁ φ).hom ≫ morphismSnakeCokernelFirst φ =
      (cokernel φ).f ≫ (morphismSnakeCokernelIso₂ φ).hom := by
  apply (cancel_epi ((cokernel.π φ).τ₁)).1
  simp only [Category.assoc, morphismSnakeCokernelIso₁_π_assoc,
    morphismSnakeCokernelFirst, cokernel.map, cokernel.π_desc,
    (cokernel.π φ).comm₁₂_assoc, morphismSnakeCokernelIso₂_π]

/-- The second component-cokernel square is the original cokernel-row projection square. -/
@[reassoc] theorem morphismSnakeCokernelIso_second :
    (morphismSnakeCokernelIso₂ φ).hom ≫ morphismSnakeCokernelSecond φ =
      (cokernel φ).g ≫ (morphismSnakeCokernelIso₃ φ).hom := by
  apply (cancel_epi ((cokernel.π φ).τ₂)).1
  simp only [Category.assoc, morphismSnakeCokernelIso₂_π_assoc,
    morphismSnakeCokernelSecond, cokernel.map, cokernel.π_desc,
    (cokernel.π φ).comm₂₃_assoc, morphismSnakeCokernelIso₃_π]

/-- The native kernel row is canonically the actual component-kernel row. -/
def morphismSnakeCanonicalKernelRowIso : kernel φ ≅ morphismSnakeCanonicalKernelRow φ :=
  ShortComplex.isoMk (morphismSnakeKernelIso₁ φ) (morphismSnakeKernelIso₂ φ)
    (morphismSnakeKernelIso₃ φ) (morphismSnakeKernelIso_first φ)
      (morphismSnakeKernelIso_second φ)

/-- The native cokernel row is canonically the actual component-cokernel row. -/
def morphismSnakeCanonicalCokernelRowIso :
    cokernel φ ≅ morphismSnakeCanonicalCokernelRow φ :=
  ShortComplex.isoMk (morphismSnakeCokernelIso₁ φ) (morphismSnakeCokernelIso₂ φ)
    (morphismSnakeCokernelIso₃ φ) (morphismSnakeCokernelIso_first φ)
      (morphismSnakeCokernelIso_second φ)

variable (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Mono T.f]

include hS hT in
/-- The actual component-kernel row is exact by the native Snake exactness result. -/
theorem morphismSnakeCanonicalKernelRow_exact :
    (morphismSnakeCanonicalKernelRow φ).Exact :=
  exact_of_iso (morphismSnakeCanonicalKernelRowIso φ)
    ((morphismSnakeInput φ hS hT).L₀_exact)

include hS hT in
/-- The actual component-cokernel row is exact by the native Snake exactness result. -/
theorem morphismSnakeCanonicalCokernelRow_exact :
    (morphismSnakeCanonicalCokernelRow φ).Exact :=
  exact_of_iso (morphismSnakeCanonicalCokernelRowIso φ)
    ((morphismSnakeInput φ hS hT).L₃_exact)

end CategoryTheory.ShortComplex
