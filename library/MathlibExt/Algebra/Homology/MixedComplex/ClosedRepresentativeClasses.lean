/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.ClosedRepresentativeDefect
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Representable B-closed classes in module categories

A B-closed chain-homology class is representable when it is the image of a
cycle killed by both b and B. The representable classes form the range of
the joint-cycle map, hence a submodule. The representative obstruction is
canonically the quotient by this submodule, and its zero classes are exactly
the representable ones.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v

namespace MixedComplex

variable {R : Type*} [Ring R]
  (M : MixedComplex (ModuleCat.{v} R)) (n : ℕ)

/-- A B-closed homology class has a representative killed by both operators. -/
def JointlyRepresentable (x : ↥(homologyBKernel (C := ModuleCat.{v} R) M n)) : Prop :=
  ∃ z : ↥(jointCycles (C := ModuleCat.{v} R) M n), jointToHomologyBKernel M n z = x

/-- The submodule of B-closed classes with jointly closed representatives. -/
def jointlyRepresentableSubmodule : Submodule R (↥(homologyBKernel (C := ModuleCat.{v} R) M n)) :=
  LinearMap.range (jointToHomologyBKernel M n).hom

/-- The range submodule has the intended elementwise meaning. -/
lemma mem_jointlyRepresentableSubmodule (x : ↥(homologyBKernel (C := ModuleCat.{v} R) M n)) :
    x ∈ jointlyRepresentableSubmodule M n ↔ JointlyRepresentable M n x :=
  Iff.rfl

/-- The zero homology class has a jointly closed representative. -/
lemma jointlyRepresentable_zero : JointlyRepresentable M n 0 := by
  exact ⟨0, map_zero _⟩

/-- Jointly representable classes are closed under addition. -/
lemma jointlyRepresentable_add {x y : ↥(homologyBKernel (C := ModuleCat.{v} R) M n)}
    (hx : JointlyRepresentable M n x) (hy : JointlyRepresentable M n y) :
    JointlyRepresentable M n (x + y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [map_add, ha, hb]⟩

/-- Jointly representable classes are closed under scalar multiplication. -/
lemma jointlyRepresentable_smul (r : R) {x : ↥(homologyBKernel (C := ModuleCat.{v} R) M n)}
    (hx : JointlyRepresentable M n x) : JointlyRepresentable M n (r • x) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨r • a, by rw [map_smul, ha]⟩

/-- A class has zero representative obstruction exactly when it is representable. -/
lemma representative_projection_eq_zero_iff (x : ↥(homologyBKernel (C := ModuleCat.{v} R) M n)) :
    cokernel.π (jointToHomologyBKernel M n) x = 0 ↔ JointlyRepresentable M n x := by
  constructor
  · intro hx
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (closedRepresentativeSequence_exact M n) x hx
  · rintro ⟨a, ha⟩
    rw [← ha]
    have h := congrArg (fun f => f a) (cokernel.condition (jointToHomologyBKernel M n))
    exact h

/-- The representative defect is the module quotient by representable classes. -/
def closedRepresentativeDefectIsoQuotient :
    closedRepresentativeDefect M n ≅
      ModuleCat.of R (↥(homologyBKernel (C := ModuleCat.{v} R) M n) ⧸ jointlyRepresentableSubmodule M n) :=
  ModuleCat.cokernelIsoRangeQuotient (jointToHomologyBKernel M n)

variable {M n}

/-- A mixed-complex map preserves classes with jointly closed representatives. -/
lemma jointlyRepresentable_map {N : MixedComplex (ModuleCat.{v} R)}
    (f : M ⟶ N) {x : ↥(homologyBKernel (C := ModuleCat.{v} R) M n)}
    (hx : JointlyRepresentable M n x) :
    JointlyRepresentable N n (homologyBKernelMap f n x) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨jointCyclesMap f n z, ?_⟩
  have h := congrArg (fun k => k z) (jointToHomologyBKernel_naturality f n)
  change jointToHomologyBKernel N n (jointCyclesMap f n z) =
    homologyBKernelMap f n (jointToHomologyBKernel M n z) at h
  rw [hz] at h
  exact h

/-- A nonzero obstruction detects the absence of a jointly closed representative. -/
lemma not_jointlyRepresentable_of_projection_ne_zero
    {x : ↥(homologyBKernel (C := ModuleCat.{v} R) M n)}
    (hx : cokernel.π (jointToHomologyBKernel M n) x ≠ 0) :
    ¬ JointlyRepresentable M n x := by
  intro h
  exact hx ((representative_projection_eq_zero_iff M n x).mpr h)

end MixedComplex
