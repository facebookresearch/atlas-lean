/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Coordinates
public import MathlibExt.Algebra.Homology.PartialTotalSuccessor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels

/-!
# Signed kernels of successive product prefixes

The original partial-total successor sequence is degreewise split and
short exact. Its opposite, mapped through the native unop equivalence,
is the actual product-prefix successor sequence. The new signed column
is therefore a kernel of the prefix transition, with its original cell
coordinates and its bicomplex naturality retained.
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

local notation "U" => HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)

/-- The original signed row, read as a cochain column. -/
abbrev column (p : ℕ) : CochainComplex C ℕ := (K.totalRow p).unop

/-- The native row quotient, read as the inclusion of a new product column. -/
def columnInclusion (p : ℕ) : column K (p + 1) ⟶ stage K (p + 1) :=
  U.map (K.partialTotalRowQuotient (p + 1)).op

/-- The successor sequence is the opposite of the existing partial-total sequence. -/
def successor (p : ℕ) : ShortComplex (CochainComplex C ℕ) :=
  (K.partialTotalSuccShortComplex p).op.map U

/-- The first object is the actual signed new column. -/
@[simp]
theorem successor_X₁ (p : ℕ) : (successor K p).X₁ = column K (p + 1) := rfl

/-- The middle object is the larger actual prefix. -/
@[simp]
theorem successor_X₂ (p : ℕ) : (successor K p).X₂ = stage K (p + 1) := rfl

/-- The last object is the smaller actual prefix. -/
@[simp]
theorem successor_X₃ (p : ℕ) : (successor K p).X₃ = stage K p := rfl

/-- The first arrow is the original column inclusion. -/
@[simp]
theorem successor_f (p : ℕ) : (successor K p).f = columnInclusion K p := rfl

/-- The second arrow is the original prefix transition. -/
@[simp]
theorem successor_g (p : ℕ) :
    (successor K p).g = transition K (Nat.le_succ p) := rfl

/-- Forgetting the new column kills its inclusion. -/
@[reassoc (attr := simp)]
theorem columnInclusion_transition (p : ℕ) :
    columnInclusion K p ≫ transition K (Nat.le_succ p) = 0 :=
  (successor K p).zero

/-- The original degreewise split sequence gives short exactness after the native equivalence. -/
theorem successor_shortExact (p : ℕ) : (successor K p).ShortExact :=
  (K.partialTotalSuccShortExact p).op.map_of_exact U

/-- The new column inclusion is monic. -/
instance columnInclusion_mono (p : ℕ) : Mono (columnInclusion K p) :=
  (successor_shortExact K p).mono_f

/-- The new column is a kernel of the actual prefix transition. -/
def columnInclusionIsKernel (p : ℕ) :
    IsLimit (KernelFork.ofι (columnInclusion K p) (columnInclusion_transition K p)) :=
  (successor_shortExact K p).fIsKernel

/-- The transition is a cokernel of the actual new-column inclusion. -/
def transitionIsCokernel (p : ℕ) :
    IsColimit (CokernelCofork.ofπ (transition K (Nat.le_succ p))
      (columnInclusion_transition K p)) :=
  (successor_shortExact K p).gIsCokernel

/-- The actual signed column identifies canonically with the chosen transition kernel. -/
def columnKernelIso (p : ℕ) :
    column K (p + 1) ≅ kernel (transition K (Nat.le_succ p)) :=
  (columnInclusionIsKernel K p).conePointUniqueUpToIso
    (kernelIsKernel (transition K (Nat.le_succ p)))

/-- The canonical kernel chart retains the original column inclusion. -/
@[reassoc (attr := simp)]
theorem columnKernelIso_hom_ι (p : ℕ) :
    (columnKernelIso K p).hom ≫ kernel.ι (transition K (Nat.le_succ p)) =
      columnInclusion K p :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (columnInclusionIsKernel K p) (kernelIsKernel (transition K (Nat.le_succ p)))
    WalkingParallelPair.zero

/-- The inverse kernel chart recovers the original transition kernel inclusion. -/
@[reassoc (attr := simp)]
theorem columnKernelIso_inv_inclusion (p : ℕ) :
    (columnKernelIso K p).inv ≫ columnInclusion K p =
      kernel.ι (transition K (Nat.le_succ p)) :=
  IsLimit.conePointUniqueUpToIso_inv_comp
    (columnInclusionIsKernel K p) (kernelIsKernel (transition K (Nat.le_succ p)))
    WalkingParallelPair.zero

/-- The chosen kernel chart is the lift of the actual column inclusion. -/
theorem columnKernelIso_hom_eq_lift (p : ℕ) :
    (columnKernelIso K p).hom = kernel.lift (transition K (Nat.le_succ p))
      (columnInclusion K p) (columnInclusion_transition K p) := by
  apply (cancel_mono (kernel.ι (transition K (Nat.le_succ p)))).1
  rw [columnKernelIso_hom_ι, kernel.lift_ι]

variable {K}
  {L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The original map of signed columns, transported through native unop. -/
def columnMap (φ : K ⟶ L) (p : ℕ) : column L p ⟶ column K p :=
  U.map (totalRowMap φ p).op

/-- The new-column inclusion is natural for the original bicomplex map. -/
@[reassoc]
theorem columnInclusion_naturality (φ : K ⟶ L) (p : ℕ) :
    columnMap φ (p + 1) ≫ columnInclusion K p =
      columnInclusion L p ≫ map φ (p + 1) := by
  change U.map (totalRowMap φ (p + 1)).op ≫
    U.map (K.partialTotalRowQuotient (p + 1)).op =
      U.map (L.partialTotalRowQuotient (p + 1)).op ≫
        U.map (K.partialTotalHom φ (p + 1)).op
  simp only [← Functor.map_comp, ← op_comp]
  rw [K.partialTotalRowQuotient_naturality]

/-- The original bicomplex map gives a morphism of successor prefix sequences. -/
def successorMap (φ : K ⟶ L) (p : ℕ) : successor L p ⟶ successor K p where
  τ₁ := columnMap φ (p + 1)
  τ₂ := map φ (p + 1)
  τ₃ := map φ p
  comm₁₂ := (columnInclusion_naturality φ p).symm
  comm₂₃ := (transition_naturality φ (Nat.le_succ p)).symm

/-- The actual transition square induces the native map of its chosen kernels. -/
def transitionKernelMap (φ : K ⟶ L) (p : ℕ) :
    kernel (transition L (Nat.le_succ p)) ⟶ kernel (transition K (Nat.le_succ p)) :=
  kernel.map (transition L (Nat.le_succ p)) (transition K (Nat.le_succ p))
    (map φ (p + 1)) (map φ p) (transition_naturality φ (Nat.le_succ p)).symm

/-- Kernel naturality follows the actual prefix square and original column map. -/
@[reassoc]
theorem columnKernelIso_naturality (φ : K ⟶ L) (p : ℕ) :
    columnMap φ (p + 1) ≫ (columnKernelIso K p).hom =
      (columnKernelIso L p).hom ≫ transitionKernelMap φ p := by
  apply (cancel_mono (kernel.ι (transition K (Nat.le_succ p)))).1
  simp only [Category.assoc, columnKernelIso_hom_ι, transitionKernelMap, kernel.map, kernel.lift_ι]
  rw [← Category.assoc, columnKernelIso_hom_ι]
  exact columnInclusion_naturality φ p

/-- Identity bicomplex maps act identically on the signed column. -/
@[simp]
theorem columnMap_id (p : ℕ) : columnMap (𝟙 K) p = 𝟙 (column K p) := by
  change U.map (totalRowMap (𝟙 K) p).op = _
  rw [totalRowMap_id, op_id, Functor.map_id]

/-- Signed-column maps reverse composition just as prefix maps do. -/
@[simp]
theorem columnMap_comp {N : HomologicalComplex₂ Cᵒᵖ
    (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (φ : K ⟶ L) (ψ : L ⟶ N) (p : ℕ) :
    columnMap (φ ≫ ψ) p = columnMap ψ p ≫ columnMap φ p := by
  change U.map (totalRowMap (φ ≫ ψ) p).op = _
  rw [totalRowMap_comp, op_comp, Functor.map_comp]

end HomologicalComplex₂.FirstQuadrantProductPrefix
