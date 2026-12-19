/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointHomologyKernel

/-!
# B kernels when the chain differential vanishes

When the chain differential is zero, the cycle inclusion and homology
projection are isomorphisms. Their composite identifies the
coefficient object with homology, intertwines B, and identifies the kernel
of the coefficient operator with the kernel of B on homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Zero chain differentials identify each coefficient object with its homology. -/
def zeroDifferentialHomologyIso (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    M.underlying.X n ≅ M.underlying.homology n :=
  (M.underlying.iCyclesIso n ((ComplexShape.down ℕ).next n) rfl
    (hM n _)).symm ≪≫
    M.underlying.isoHomologyπ ((ComplexShape.down ℕ).prev n) n rfl (hM _ n)

/-- The coordinate isomorphism sends a cycle to its homology projection. -/
@[reassoc (attr := simp)]
lemma zeroDifferentialHomologyIso_cycles (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    M.underlying.iCycles n ≫ (zeroDifferentialHomologyIso M hM n).hom =
      M.underlying.homologyπ n := by
  simp only [zeroDifferentialHomologyIso, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.isoHomologyπ_hom, ← Category.assoc,
    HomologicalComplex.iCyclesIso_hom_inv_id, Category.id_comp]

/-- The homology coordinate map intertwines the coefficient B operator. -/
@[reassoc]
lemma zeroDifferentialHomologyIso_B (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    (zeroDifferentialHomologyIso M hM n).hom ≫ M.homologyB n =
      M.B n ≫ (zeroDifferentialHomologyIso M hM (n + 1)).hom := by
  letI : IsIso (M.underlying.iCycles n) :=
    M.underlying.isIso_iCycles n ((ComplexShape.down ℕ).next n) rfl (hM n _)
  apply (cancel_epi (M.underlying.iCycles n)).1
  rw [← Category.assoc, zeroDifferentialHomologyIso_cycles,
    M.homologyπ_homologyB, ← zeroDifferentialHomologyIso_cycles M hM (n + 1),
    ← Category.assoc, M.cyclesB_iCycles, Category.assoc]

/-- The coordinate maps are natural in morphisms of zero-differential complexes. -/
@[reassoc]
lemma zeroDifferentialHomologyIso_naturality {M N : MixedComplex C}
    (hM : ∀ i j, M.underlying.d i j = 0)
    (hN : ∀ i j, N.underlying.d i j = 0) (f : M ⟶ N) (n : ℕ) :
    f.underlying.f n ≫ (zeroDifferentialHomologyIso N hN n).hom =
      (zeroDifferentialHomologyIso M hM n).hom ≫
        HomologicalComplex.homologyMap f.underlying n := by
  letI : IsIso (M.underlying.iCycles n) :=
    M.underlying.isIso_iCycles n ((ComplexShape.down ℕ).next n) rfl (hM n _)
  apply (cancel_epi (M.underlying.iCycles n)).1
  rw [← Category.assoc, ← HomologicalComplex.cyclesMap_i,
    Category.assoc, zeroDifferentialHomologyIso_cycles,
    ← Category.assoc, zeroDifferentialHomologyIso_cycles,
    HomologicalComplex.homologyπ_naturality]

/-- The coefficient B kernel maps to the B kernel on homology. -/
def zeroDifferentialBKernelMap (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    kernel (M.B n) ⟶ homologyBKernel M n :=
  kernel.map (M.B n) (M.homologyB n)
    (zeroDifferentialHomologyIso M hM n).hom
    (zeroDifferentialHomologyIso M hM (n + 1)).hom
    (zeroDifferentialHomologyIso_B M hM n).symm

/-- The B-kernel map is an isomorphism because both coordinate maps are isomorphisms. -/
instance isIso_zeroDifferentialBKernelMap (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    IsIso (zeroDifferentialBKernelMap M hM n) := by
  dsimp only [zeroDifferentialBKernelMap]
  infer_instance

/-- The B-closed coefficient module and B-closed homology have the same coordinates. -/
def zeroDifferentialBKernelIso (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    kernel (M.B n) ≅ homologyBKernel M n :=
  asIso (zeroDifferentialBKernelMap M hM n)

/-- The B-kernel isomorphism retains the coefficient-to-homology coordinate map. -/
@[reassoc (attr := simp)]
lemma zeroDifferentialBKernelIso_hom_ι (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    (zeroDifferentialBKernelIso M hM n).hom ≫ kernel.ι (M.homologyB n) =
      kernel.ι (M.B n) ≫ (zeroDifferentialHomologyIso M hM n).hom := by
  simp only [zeroDifferentialBKernelIso, asIso_hom, zeroDifferentialBKernelMap,
    kernel.map, kernel.lift_ι]

/-- The inverse B-kernel chart recovers the coefficient value of a homology class. -/
@[reassoc (attr := simp)]
lemma zeroDifferentialBKernelIso_inv_ι (M : MixedComplex C)
    (hM : ∀ i j, M.underlying.d i j = 0) (n : ℕ) :
    (zeroDifferentialBKernelIso M hM n).inv ≫ kernel.ι (M.B n) =
      kernel.ι (M.homologyB n) ≫ (zeroDifferentialHomologyIso M hM n).inv := by
  apply (cancel_epi (zeroDifferentialBKernelIso M hM n).hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [Category.assoc, zeroDifferentialBKernelIso_hom_ι_assoc,
    Iso.hom_inv_id, Category.comp_id]

end MixedComplex
