/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Window
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The actual graded quotient is the signed new column

The tail inclusion followed by the next prefix projection lands in the
kernel of the prefix transition. Its pullback square with that projection
proves that it is epic. The larger tail is its kernel, so the categorical
quotient of the actual tails is the original signed column. The quotient
characteristic retains the original total and its actual prefix maps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The adjacent actual window projection lands in the native transition kernel. -/
abbrev tailToTransitionKernel (p : ℕ) :
    tail K p ⟶ kernel (transition K (Nat.le_succ p)) :=
  windowProjection K (Nat.le_succ p)

/-- The kernel lift reads the original tail inclusion and next prefix projection. -/
@[reassoc (attr := simp)]
theorem tailToTransitionKernel_ι (p : ℕ) :
    tailToTransitionKernel K p ≫ kernel.ι (transition K (Nat.le_succ p)) =
      tailι K p ≫ projection K (p + 1) :=
  windowProjection_ι K (Nat.le_succ p)

/-- The original tail projects to the signed new column through its earned kernel chart. -/
def tailToColumn (p : ℕ) : tail K p ⟶ column K (p + 1) :=
  tailToTransitionKernel K p ≫ (columnKernelIso K p).inv

/-- The column projection retains the exact original inclusion and next prefix map. -/
@[reassoc (attr := simp)]
theorem tailToColumn_inclusion (p : ℕ) :
    tailToColumn K p ≫ columnInclusion K p = tailι K p ≫ projection K (p + 1) := by
  simp only [tailToColumn, Category.assoc, columnKernelIso_inv_inclusion,
    tailToTransitionKernel_ι]

/-- The adjacent actual window is the pullback of the next prefix projection. -/
theorem tailToTransitionKernel_isPullback (p : ℕ) :
    IsPullback (tailι K p) (tailToTransitionKernel K p)
      (projection K (p + 1)) (kernel.ι (transition K (Nat.le_succ p))) :=
  windowProjection_isPullback K (Nat.le_succ p)

/-- The adjacent kernel lift is epic by the actual window pullback. -/
instance tailToTransitionKernel_epi (p : ℕ) : Epi (tailToTransitionKernel K p) :=
  inferInstanceAs (Epi (windowProjection K (Nat.le_succ p)))

/-- The original tail-to-column map is epic, with no prescribed quotient-isomorphism premise. -/
instance tailToColumn_epi (p : ℕ) : Epi (tailToColumn K p) := by
  dsimp only [tailToColumn]
  infer_instance

/-- The adjacent larger tail is killed by the actual column projection. -/
@[reassoc (attr := simp)]
theorem tailStep_toColumn (p : ℕ) : tailStep K p ≫ tailToColumn K p = 0 := by
  apply (cancel_mono (columnInclusion K p)).1
  rw [Category.assoc, tailToColumn_inclusion, ← Category.assoc, tailMap_ι,
    tailι_projection, Limits.zero_comp]

/-- The adjacent actual window kernel is unchanged by its earned column chart. -/
def tailStepIsKernel (p : ℕ) :
    IsLimit (KernelFork.ofι (tailStep K p) (tailStep_toColumn K p)) := by
  apply KernelFork.isLimitOfIsLimitOfIff'
    (tailMapIsWindowKernel K (Nat.le_succ p)) (tailToColumn K p)
  intro A f
  constructor
  · intro hf
    simpa only [tailToColumn, ← Category.assoc, hf, Limits.zero_comp]
  · intro hf
    apply (cancel_mono (columnKernelIso K p).inv).1
    simpa only [tailToColumn, Category.assoc, Limits.zero_comp] using hf

/-- The actual adjacent tails and original signed column form a short complex. -/
def gradedSequence (p : ℕ) : ShortComplex (CochainComplex C ℕ) :=
  ShortComplex.mk (tailStep K p) (tailToColumn K p) (tailStep_toColumn K p)

/-- The computed tail sequence is exact because its first map is the actual kernel. -/
theorem gradedSequence_exact (p : ℕ) : (gradedSequence K p).Exact :=
  ShortComplex.exact_of_f_is_kernel (gradedSequence K p) (tailStepIsKernel K p)

/-- The actual tail quotient sequence is short exact. -/
theorem gradedSequence_shortExact (p : ℕ) : (gradedSequence K p).ShortExact :=
  ShortComplex.ShortExact.mk' (gradedSequence_exact K p) inferInstance inferInstance

/-- The original column projection is a cokernel of the actual adjacent tail step. -/
def tailToColumnIsCokernel (p : ℕ) :
    IsColimit (CokernelCofork.ofπ (tailToColumn K p) (tailStep_toColumn K p)) :=
  (gradedSequence_shortExact K p).gIsCokernel

/-- The associated graded quotient of the actual filtration is the original signed column. -/
def gradedColumnIso (p : ℕ) : graded K p ≅ column K (p + 1) :=
  (cokernelIsCokernel (tailStep K p)).coconePointUniqueUpToIso
    (tailToColumnIsCokernel K p)

/-- The categorical graded projection is the computed original column projection. -/
@[reassoc (attr := simp)]
theorem gradedπ_gradedColumnIso (p : ℕ) :
    gradedπ K p ≫ (gradedColumnIso K p).hom = tailToColumn K p := by
  simp only [gradedColumnIso, gradedπ, IsColimit.comp_coconePointUniqueUpToIso_hom]

/-- The graded quotient characteristic retains the same total and original prefix. -/
@[reassoc]
theorem gradedColumnIso_original_projection (p : ℕ) :
    gradedπ K p ≫ (gradedColumnIso K p).hom ≫ columnInclusion K p =
      tailι K p ≫ projection K (p + 1) := by
  rw [← Category.assoc, gradedπ_gradedColumnIso, tailToColumn_inclusion]

/-- The actual graded comparison is the unique descent of the original column projection. -/
theorem gradedColumnIso_hom_eq_desc (p : ℕ) :
    (gradedColumnIso K p).hom = cokernel.desc (tailStep K p)
      (tailToColumn K p) (tailStep_toColumn K p) := by
  apply (cancel_epi (gradedπ K p)).1
  rw [gradedπ_gradedColumnIso, cokernel.π_desc]

variable {K}
  {L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- Original bicomplex maps commute with the tail-to-column characteristic. -/
@[reassoc]
theorem tailToColumn_naturality (φ : K ⟶ L) (p : ℕ) :
    tailHom φ p ≫ tailToColumn K p = tailToColumn L p ≫ columnMap φ (p + 1) := by
  apply (cancel_mono (columnInclusion K p)).1
  calc
    _ = tailι L p ≫ totalMap φ ≫ projection K (p + 1) := by
      rw [Category.assoc, tailToColumn_inclusion, ← Category.assoc, tailHom_ι]
    _ = tailι L p ≫ projection L (p + 1) ≫ map φ (p + 1) := by
      rw [Category.assoc, projection_naturality]
    _ = tailToColumn L p ≫ columnInclusion L p ≫ map φ (p + 1) := by
      rw [← Category.assoc, tailToColumn_inclusion]
    _ = _ := by
      rw [Category.assoc, ← columnInclusion_naturality, ← Category.assoc]

/-- The actual associated-graded comparison is natural for original bicomplex maps. -/
@[reassoc]
theorem gradedColumnIso_naturality (φ : K ⟶ L) (p : ℕ) :
    gradedHom φ p ≫ (gradedColumnIso K p).hom =
      (gradedColumnIso L p).hom ≫ columnMap φ (p + 1) := by
  apply (cancel_epi (gradedπ L p)).1
  rw [← Category.assoc, gradedπ_gradedHom, Category.assoc, gradedπ_gradedColumnIso,
    ← Category.assoc, gradedπ_gradedColumnIso]
  exact tailToColumn_naturality φ p

end HomologicalComplex₂.FirstQuadrantProductPrefix
