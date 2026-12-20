/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyComparisonDefect

/-!
# Original cycle-class criteria for defect lifts and descents

The public cycle-projection characteristic detects when an original mapped
cycle class lies in the comparison kernel. Its native kernel lift is unique.
Dually, a map annihilating the actual mapped cycle-class composite descends
uniquely through the comparison cokernel. Preservation of the local homology
cokernel supplies the epimorphism used for that criterion.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.HomologyComparisonDefect

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] (S : ShortComplex C)
  [PreservesColimit (parallelPair S.toCycles 0) F]

/-- A mapped original cycle class with zero actual image has its native defect-kernel lift. -/
def liftCycleClass {X : D} (z : X ⟶ F.obj S.cycles)
    (hz : z ≫ homologyCyclesComparison S F ≫ (S.map F).homologyπ = 0) : X ⟶ kernelObj F S :=
  kernel.lift (homologyCokernelComparison S F) (z ≫ F.map S.homologyπ) (by
    rw [Category.assoc, map_homologyπ_homologyCokernelComparison]
    simpa only [Category.assoc] using hz)

/-- The native lift retains the actual original mapped cycle-class projection. -/
@[reassoc (attr := simp)]
lemma liftCycleClass_ι {X : D} (z : X ⟶ F.obj S.cycles)
    (hz : z ≫ homologyCyclesComparison S F ≫ (S.map F).homologyπ = 0) :
    liftCycleClass F S z hz ≫ kernel.ι (homologyCokernelComparison S F) =
      z ≫ F.map S.homologyπ := by
  dsimp only [liftCycleClass]
  rw [kernel.lift_ι]

/-- The lift of the actual original cycle class is unique on its kernel inclusion. -/
lemma liftCycleClass_unique {X : D} (z : X ⟶ F.obj S.cycles)
    (hz : z ≫ homologyCyclesComparison S F ≫ (S.map F).homologyπ = 0)
    (k : X ⟶ kernelObj F S)
    (hk : k ≫ kernel.ι (homologyCokernelComparison S F) = z ≫ F.map S.homologyπ) :
    k = liftCycleClass F S z hz := by
  apply (cancel_mono (kernel.ι (homologyCokernelComparison S F))).1
  rw [liftCycleClass_ι]
  exact hk

/-- Annihilation after comparison is detected on the original mapped cycle-class composite. -/
lemma comparison_comp_zero_iff {Y : D} (d : (S.map F).homology ⟶ Y) :
    homologyCokernelComparison S F ≫ d = 0 ↔
      homologyCyclesComparison S F ≫ (S.map F).homologyπ ≫ d = 0 := by
  letI : Epi (F.map S.homologyπ) := ShortComplex.map_homologyπ_epi S F
  constructor
  · intro h
    have hv := congrArg (fun f => F.map S.homologyπ ≫ f) h
    simpa only [Category.assoc, map_homologyπ_homologyCokernelComparison_assoc,
      comp_zero] using hv
  · intro h
    apply (cancel_epi (F.map S.homologyπ)).1
    simp only [Category.assoc, map_homologyπ_homologyCokernelComparison_assoc, h, comp_zero]

/-- An actual map annihilating the mapped cycle-class composite has a native defect descent. -/
def descendCycleClasses {Y : D} (d : (S.map F).homology ⟶ Y)
    (hd : homologyCyclesComparison S F ≫ (S.map F).homologyπ ≫ d = 0) : cokernelObj F S ⟶ Y :=
  cokernel.desc (homologyCokernelComparison S F) d ((comparison_comp_zero_iff F S d).2 hd)

/-- The native defect descent retains the actual map on mapped-row homology. -/
@[reassoc (attr := simp)]
lemma π_descendCycleClasses {Y : D} (d : (S.map F).homology ⟶ Y)
    (hd : homologyCyclesComparison S F ≫ (S.map F).homologyπ ≫ d = 0) :
    cokernel.π (homologyCokernelComparison S F) ≫ descendCycleClasses F S d hd = d := by
  dsimp only [descendCycleClasses]
  rw [cokernel.π_desc]

/-- The original cycle-annihilating map determines its defect descent uniquely. -/
lemma descendCycleClasses_unique {Y : D} (d : (S.map F).homology ⟶ Y)
    (hd : homologyCyclesComparison S F ≫ (S.map F).homologyπ ≫ d = 0)
    (k : cokernelObj F S ⟶ Y) (hk : cokernel.π (homologyCokernelComparison S F) ≫ k = d) :
    k = descendCycleClasses F S d hd := by
  apply (cancel_epi (cokernel.π (homologyCokernelComparison S F))).1
  rw [π_descendCycleClasses]
  exact hk

end CategoryTheory.ShortComplex.HomologyComparisonDefect
