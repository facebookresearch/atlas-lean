/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCycles

/-!
# Joint cycles in degree zero

The chain differential leaving degree zero vanishes. Pairing it with B
therefore has the same kernel as B itself. The comparison follows from the
kernel map through the split inclusion of the second product factor.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The chain differential out of degree zero vanishes. -/
lemma jointCycles_degreeZero_d (M : MixedComplex C) :
    M.underlying.d 0 ((ComplexShape.down ℕ).next 0) = 0 := by
  rw [ChainComplex.next_nat_zero]
  exact M.underlying.shape 0 0 (by simp only [ComplexShape.down_Rel]; decide)

/-- In degree zero, the joint kernel is canonically the kernel of B. -/
def zeroJointKernelIso (M : MixedComplex C) :
    kernel (M.B 0) ≅ jointCycles M 0 := by
  let q : M.underlying.X 1 ⟶
      M.underlying.X ((ComplexShape.down ℕ).next 0) ⨯ M.underlying.X 1 :=
    prod.lift 0 (𝟙 _)
  have hq : q ≫ prod.snd = 𝟙 _ := by
    simp only [q, prod.lift_snd]
  letI : IsSplitMono q := ⟨⟨{ retraction := prod.snd, id := hq }⟩⟩
  have w : M.B 0 ≫ q = (𝟙 (M.underlying.X 0)) ≫ jointCyclesArrow M 0 := by
    apply prod.hom_ext
    · simp only [q, jointCyclesArrow, Category.assoc, prod.lift_fst,
        comp_zero, jointCycles_degreeZero_d, Category.id_comp]
    · simp only [q, jointCyclesArrow, Category.assoc, prod.lift_snd,
        Category.comp_id, Category.id_comp]
  exact asIso (kernel.map (M.B 0) (jointCyclesArrow M 0) (𝟙 _) q w)

/-- The zero-degree kernel isomorphism preserves the inclusion into the mixed object. -/
@[reassoc (attr := simp)]
lemma zeroJointKernelIso_hom_ι (M : MixedComplex C) :
    (zeroJointKernelIso M).hom ≫ kernel.ι (jointCyclesArrow M 0) =
      kernel.ι (M.B 0) := by
  simp only [zeroJointKernelIso, asIso_hom, kernel.map,
    kernel.lift_ι, Category.comp_id]

/-- The inverse zero-degree comparison also preserves the inclusion. -/
@[reassoc (attr := simp)]
lemma zeroJointKernelIso_inv_ι (M : MixedComplex C) :
    (zeroJointKernelIso M).inv ≫ kernel.ι (M.B 0) =
      kernel.ι (jointCyclesArrow M 0) := by
  calc
    (zeroJointKernelIso M).inv ≫ kernel.ι (M.B 0) =
        (zeroJointKernelIso M).inv ≫
          ((zeroJointKernelIso M).hom ≫ kernel.ι (jointCyclesArrow M 0)) := by
      rw [zeroJointKernelIso_hom_ι]
    _ = kernel.ι (jointCyclesArrow M 0) := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The zero-degree kernel chart respects mixed-complex morphisms. -/
lemma zeroJointKernelIso_naturality {M N : MixedComplex C} (f : M ⟶ N) :
    kernel.map (M.B 0) (N.B 0) (f.underlying.f 0) (f.underlying.f 1)
        (f.comm_B 0).symm ≫ (zeroJointKernelIso N).hom =
      (zeroJointKernelIso M).hom ≫ jointCyclesMap f 0 := by
  apply (cancel_mono (kernel.ι (jointCyclesArrow N 0))).1
  rw [Category.assoc, zeroJointKernelIso_hom_ι,
    Category.assoc, jointCyclesMap_ι, ← Category.assoc,
    zeroJointKernelIso_hom_ι]
  simp only [kernel.map, kernel.lift_ι]

end MixedComplex
