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
@[implicit_reducible]
def cyclesBComplex (M : MixedComplex C) : CochainComplex C ℕ :=
  CochainComplex.of (fun n => M.underlying.cycles n) (fun n => M.cyclesB n)
    (cyclesB_comp_cyclesB M)

/-- A mixed-complex map acts on the B complex of chain cycles. -/
def cyclesBComplexMap {M N : MixedComplex C} (f : M ⟶ N) :
    cyclesBComplex M ⟶ cyclesBComplex N :=
  CochainComplex.ofHom (X := cyclesBComplex M) (Y := cyclesBComplex N)
    (fun n => HomologicalComplex.cyclesMap f.underlying n) (by
      intro n
      have hM : (cyclesBComplex M).d n (n + 1) = M.cyclesB n :=
        CochainComplex.of_d (fun k => M.underlying.cycles k) (fun k => M.cyclesB k) n
      have hN : (cyclesBComplex N).d n (n + 1) = N.cyclesB n :=
        CochainComplex.of_d (fun k => N.underlying.cycles k) (fun k => N.cyclesB k) n
      rw [hM, hN]
      exact M.cyclesB_naturality n f)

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
  change HomologicalComplex.cyclesMap (𝟙 M.underlying) n =
    𝟙 (M.underlying.cycles n)
  exact HomologicalComplex.cyclesMap_id M.underlying n

/-- The cochain map on cycles preserves composition. -/
@[simp]
lemma cyclesBComplexMap_comp {M N P : MixedComplex C}
    (f : M ⟶ N) (g : N ⟶ P) :
    cyclesBComplexMap (f ≫ g) = cyclesBComplexMap f ≫ cyclesBComplexMap g := by
  apply HomologicalComplex.hom_ext
  intro n
  change HomologicalComplex.cyclesMap (f.underlying ≫ g.underlying) n =
    HomologicalComplex.cyclesMap f.underlying n ≫ HomologicalComplex.cyclesMap g.underlying n
  exact HomologicalComplex.cyclesMap_comp f.underlying g.underlying n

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
  (cyclesBComplex M).liftCycles (i := n)
    (show jointCycles M n ⟶ (cyclesBComplex M).X n from jointToCycles M n)
    (n + 1) (by simp) (by
      have hd : (cyclesBComplex M).d n (n + 1) = M.cyclesB n :=
        CochainComplex.of_d (fun k => M.underlying.cycles k) (fun k => M.cyclesB k) n
      rw [hd]
      exact jointToCycles_cyclesB M n)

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
      let i : (cyclesBComplex M).cycles n ⟶ M.underlying.cycles n :=
        (cyclesBComplex M).iCycles n
      let d := M.underlying.d n ((ComplexShape.down ℕ).next n)
      have hd : (cyclesBComplex M).d n (n + 1) = M.cyclesB n :=
        CochainComplex.of_d (fun k => M.underlying.cycles k) (fun k => M.cyclesB k) n
      have hz : i ≫ M.cyclesB n = 0 := by
        change i ≫ M.cyclesB n = 0
        rw [← hd]
        exact (cyclesBComplex M).iCycles_d n (n + 1)
      have hb : (i ≫ M.underlying.iCycles n) ≫ d = 0 := by
        change (i ≫ M.underlying.iCycles n) ≫
            M.underlying.d n ((ComplexShape.down ℕ).next n) = 0
        rw [Category.assoc, M.underlying.iCycles_d, comp_zero]
      have hB : (i ≫ M.underlying.iCycles n) ≫ M.B n = 0 := by
        calc
          _ = i ≫ (M.underlying.iCycles n ≫ M.B n) := Category.assoc _ _ _
          _ = i ≫ (M.cyclesB n ≫ M.underlying.iCycles (n + 1)) :=
            congrArg (fun f : M.underlying.cycles n ⟶ M.underlying.X (n + 1) => i ≫ f)
              (M.cyclesB_iCycles n).symm
          _ = (i ≫ M.cyclesB n) ≫ M.underlying.iCycles (n + 1) :=
            (Category.assoc _ _ _).symm
          _ = 0 := by rw [hz, zero_comp]
      change (i ≫ M.underlying.iCycles n) ≫ prod.lift d (M.B n) = 0
      rw [prod.comp_lift, hb, hB]
      exact prod.hom_ext (by simp only [prod.lift_fst, zero_comp])
        (by simp only [prod.lift_snd, zero_comp]))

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
    rw [Category.assoc, cyclesBKernelToJoint_ι]
    exact (jointCyclesBKernel_iCycles_assoc M n (M.underlying.iCycles n)).trans
      ((jointToCycles_iCycles M n).trans (Category.id_comp _).symm)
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
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i, jointCyclesBKernel_iCycles,
    jointCyclesBKernel_iCycles_assoc, cyclesBComplexMap_f]
  exact jointToCycles_naturality f n

/-- The joint-kernel chart is natural in the mixed complex. -/
def jointCyclesBKernelNatIso (n : ℕ) :
    jointCyclesFunctor C n ≅
      cyclesBComplexFunctor C ⋙
        HomologicalComplex.cyclesFunctor C (ComplexShape.up ℕ) n :=
  NatIso.ofComponents (fun M => jointCyclesBKernelIso M n)
    (fun f => jointCyclesBKernel_naturality f n)

end MixedComplex
