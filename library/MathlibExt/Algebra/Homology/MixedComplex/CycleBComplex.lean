/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCycles

/-!
# The mixed operator on chain cycles

The operator B restricts to the cycles of b and remains square zero there.
These cycle objects form a cochain complex, functorial in mixed-complex maps.
Its cycles are canonically the joint kernel of b and B.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace MixedComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The restricted mixed operator squares to zero on chain cycles. -/
@[reassoc (attr := simp)]
lemma cyclesB_comp_cyclesB (M : MixedComplex C) (n : ℕ) :
    M.cyclesB n ≫ M.cyclesB (n + 1) = 0 := by
  apply (cancel_mono (M.underlying.iCycles (n + 2))).1
  calc
    (M.cyclesB n ≫ M.cyclesB (n + 1)) ≫ M.underlying.iCycles (n + 2) =
        M.cyclesB n ≫ (M.underlying.iCycles (n + 1) ≫ M.B (n + 1)) := by
      rw [Category.assoc, M.cyclesB_iCycles]
    _ = (M.underlying.iCycles n ≫ M.B n) ≫ M.B (n + 1) := by
      rw [← Category.assoc, M.cyclesB_iCycles]
    _ = 0 := by
      rw [Category.assoc, M.B_comp_B, comp_zero]
    _ = (0 : M.underlying.cycles n ⟶ M.underlying.cycles (n + 2)) ≫
        M.underlying.iCycles (n + 2) := by
      rw [zero_comp]

/-- The cochain complex of chain-cycle objects with differential B. -/
def cyclesBComplex (M : MixedComplex C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => M.underlying.cycles n) M.cyclesB
    (cyclesB_comp_cyclesB M)

/-- A mixed-complex map acts on the B complex of chain cycles. -/
def cyclesBComplexMap {M N : MixedComplex C} (f : M ⟶ N) :
    cyclesBComplex M ⟶ cyclesBComplex N :=
  CochainComplex.ofHom (fun n => HomologicalComplex.cyclesMap f.underlying n)
    (fun n => by
      simpa only [cyclesBComplex, CochainComplex.of_d] using
        M.cyclesB_naturality n f)

/-- The cochain map has the map on chain cycles as its component. -/
@[simp]
lemma cyclesBComplexMap_f {M N : MixedComplex C} (f : M ⟶ N) (n : ℕ) :
    (cyclesBComplexMap f).f n = HomologicalComplex.cyclesMap f.underlying n :=
  rfl

/-- Identity mixed-complex maps induce identity cochain maps. -/
@[simp]
lemma cyclesBComplexMap_id (M : MixedComplex C) :
    cyclesBComplexMap (𝟙 M) = 𝟙 (cyclesBComplex M) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [cyclesBComplexMap_f, id_underlying,
    HomologicalComplex.cyclesMap_id, HomologicalComplex.id_f]

/-- The cochain map on cycles preserves composition. -/
@[simp]
lemma cyclesBComplexMap_comp {M N P : MixedComplex C}
    (f : M ⟶ N) (g : N ⟶ P) :
    cyclesBComplexMap (f ≫ g) = cyclesBComplexMap f ≫ cyclesBComplexMap g := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [cyclesBComplexMap_f, comp_underlying,
    HomologicalComplex.cyclesMap_comp, HomologicalComplex.comp_f]

/-- The B cochain complex of chain cycles is a functor. -/
def cyclesBComplexFunctor (C : Type u) [Category.{v} C] [Abelian C] :
    MixedComplex C ⥤ CochainComplex C ℕ where
  obj M := cyclesBComplex M
  map f := cyclesBComplexMap f
  map_id M := cyclesBComplexMap_id M
  map_comp f g := cyclesBComplexMap_comp f g

/-- Joint cycles lift to the cycles of the restricted B complex. -/
def jointCyclesBKernel (M : MixedComplex C) (n : ℕ) :
    jointCycles M n ⟶ (cyclesBComplex M).cycles n :=
  (cyclesBComplex M).liftCycles (jointToCycles M n) (n + 1) (by simp) (by
    simpa only [cyclesBComplex, CochainComplex.of_d] using
      jointToCycles_cyclesB M n)

/-- The lift to B cycles has the prescribed chain-cycle component. -/
@[reassoc (attr := simp)]
lemma jointCyclesBKernel_iCycles (M : MixedComplex C) (n : ℕ) :
    jointCyclesBKernel M n ≫ (cyclesBComplex M).iCycles n = jointToCycles M n := by
  simp only [jointCyclesBKernel, HomologicalComplex.liftCycles_i]

/-- A cycle of the restricted B complex gives a joint cycle in the underlying degree. -/
def cyclesBKernelToJoint (M : MixedComplex C) (n : ℕ) :
    (cyclesBComplex M).cycles n ⟶ jointCycles M n :=
  kernel.lift (jointCyclesArrow M n)
    ((cyclesBComplex M).iCycles n ≫ M.underlying.iCycles n) (by
      apply prod.hom_ext
      · simp only [jointCyclesArrow, Category.assoc, prod.lift_fst,
          M.underlying.iCycles_d, comp_zero, zero_comp]
      · simp only [jointCyclesArrow, Category.assoc, prod.lift_snd, zero_comp]
        have hz : (cyclesBComplex M).iCycles n ≫ M.cyclesB n = 0 := by
          simpa only [cyclesBComplex, CochainComplex.of_d] using
            (cyclesBComplex M).iCycles_d n (n + 1)
        rw [← M.cyclesB_iCycles, ← Category.assoc, hz, zero_comp])

/-- The inverse joint-cycle map retains both cycle inclusions. -/
@[reassoc (attr := simp)]
lemma cyclesBKernelToJoint_ι (M : MixedComplex C) (n : ℕ) :
    cyclesBKernelToJoint M n ≫ kernel.ι (jointCyclesArrow M n) =
      (cyclesBComplex M).iCycles n ≫ M.underlying.iCycles n := by
  simp only [cyclesBKernelToJoint, kernel.lift_ι]

/-- Joint cycles and cycles of the B complex are canonically isomorphic. -/
def jointCyclesBKernelIso (M : MixedComplex C) (n : ℕ) :
    jointCycles M n ≅ (cyclesBComplex M).cycles n where
  hom := jointCyclesBKernel M n
  inv := cyclesBKernelToJoint M n
  hom_inv_id := by
    apply (cancel_mono (kernel.ι (jointCyclesArrow M n))).1
    rw [Category.assoc, cyclesBKernelToJoint_ι, ← Category.assoc,
      jointCyclesBKernel_iCycles, jointToCycles_iCycles, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono ((cyclesBComplex M).iCycles n)).1
    apply (cancel_mono (M.underlying.iCycles n)).1
    simp only [Category.assoc, jointCyclesBKernel_iCycles_assoc,
      jointToCycles_iCycles, cyclesBKernelToJoint_ι, Category.id_comp]

/-- The joint-cycle comparison respects mixed-complex morphisms. -/
lemma jointCyclesBKernel_naturality {M N : MixedComplex C}
    (f : M ⟶ N) (n : ℕ) :
    jointCyclesMap f n ≫ jointCyclesBKernel N n =
      jointCyclesBKernel M n ≫
        HomologicalComplex.cyclesMap (cyclesBComplexMap f) n := by
  apply (cancel_mono ((cyclesBComplex N).iCycles n)).1
  rw [Category.assoc, jointCyclesBKernel_iCycles, Category.assoc,
    HomologicalComplex.cyclesMap_i, ← Category.assoc,
    jointCyclesBKernel_iCycles]
  change jointCyclesMap f n ≫ jointToCycles N n =
    jointToCycles M n ≫ HomologicalComplex.cyclesMap f.underlying n
  exact jointToCycles_naturality f n

/-- The joint-kernel chart is natural in the mixed complex. -/
def jointCyclesBKernelNatIso (n : ℕ) :
    jointCyclesFunctor C n ≅
      cyclesBComplexFunctor C ⋙
        HomologicalComplex.cyclesFunctor C (ComplexShape.up ℕ) n :=
  NatIso.ofComponents (fun M => jointCyclesBKernelIso M n)
    (fun f => jointCyclesBKernel_naturality f n)

end MixedComplex
