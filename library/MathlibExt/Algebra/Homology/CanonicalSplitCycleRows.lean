/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SplitCycleRowHomotopyModel
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Canonical cycles, boundaries and projective split rows

Boundaries are the native kernel of the homology class projection. The
original differential induces the actual epic map onto adjacent boundaries.
Its kernel is the original cycles inclusion. Actual projective homology
and boundary objects therefore give both native splittings and the
constructed row homotopy model, without an assumed comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- The actual differential factors through the native boundary object,
the kernel of the homology projection at its target degree. This definition
uses only the original toCycles map and its zero homology class. -/
def toCycleBoundaries (i j : ι) : K.X i ⟶ kernel (K.homologyπ j) :=
  kernel.lift (K.homologyπ j) (K.toCycles i j) (K.toCycles_comp_homologyπ i j)

/-- The actual term-to-boundaries map retains its original toCycles map
under the native kernel inclusion. -/
@[reassoc]
lemma toCycleBoundaries_comp_ι (i j : ι) :
    K.toCycleBoundaries i j ≫ kernel.ι (K.homologyπ j) = K.toCycles i j :=
  kernel.lift_ι _ _ _

/-- The actual boundary inclusion followed by the cycles inclusion gives
the original differential, with its original source and target degrees. -/
@[reassoc]
lemma toCycleBoundaries_comp_iCycles (i j : ι) :
    K.toCycleBoundaries i j ≫ kernel.ι (K.homologyπ j) ≫ K.iCycles j = K.d i j := by
  rw [← Category.assoc, toCycleBoundaries_comp_ι, K.toCycles_i]

/-- The original cycles inclusion is killed by the actual adjacent
term-to-boundaries map. The equality holds for any two original indices. -/
@[reassoc]
lemma iCycles_toCycleBoundaries (i j : ι) :
    K.iCycles i ≫ K.toCycleBoundaries i j = 0 := by
  apply (cancel_mono (kernel.ι (K.homologyπ j))).mp
  rw [Category.assoc, toCycleBoundaries_comp_ι, zero_comp]
  apply (cancel_mono (K.iCycles j)).mp
  rw [Category.assoc, K.toCycles_i, K.iCycles_d, zero_comp]

/-- When i is the actual predecessor of j, native homology-cokernel
exactness makes the original term-to-boundaries map epic. This is a
particular kernel-lift epimorphism, not a preservation assumption. -/
lemma epi_toCycleBoundaries (i j : ι) (hi : c.prev j = i) :
    Epi (K.toCycleBoundaries i j) := by
  let S := ShortComplex.mk (K.toCycles i j) (K.homologyπ j)
    (K.toCycles_comp_homologyπ i j)
  have hS : S.Exact :=
    ShortComplex.exact_of_g_is_cokernel (K.homologyIsCokernel i j hi)
  exact CategoryTheory.ShortComplex.Exact.epi_kernelLift (S := S) hS

/-- When j is the actual successor of i, the original cycles inclusion
is the kernel of the term-to-boundaries map. The universal lift is the
native liftCycles of the original differential. -/
def toCycleBoundariesIsKernel (i j : ι) (hj : c.next i = j) :
    IsLimit (KernelFork.ofι (K.iCycles i) (K.iCycles_toCycleBoundaries i j)) := by
  refine KernelFork.IsLimit.ofι' (K.iCycles i) (K.iCycles_toCycleBoundaries i j) ?_
  intro T k hk
  have hf : k ≫ K.d i j = 0 := by
    rw [← K.toCycleBoundaries_comp_iCycles i j,
      ← Category.assoc k (K.toCycleBoundaries i j)
        (kernel.ι (K.homologyπ j) ≫ K.iCycles j), hk, zero_comp]
  exact ⟨K.liftCycles k j hj hf, K.liftCycles_i k j hj hf⟩

/-- Both actual neighbour equations make cycles, original terms and
adjacent boundaries an actual short exact sequence. No kernel model or
short exactness result is supplied as input. -/
lemma shortExact_iCycles_toCycleBoundaries (i j : ι)
    (hi : c.prev j = i) (hj : c.next i = j) :
    (ShortComplex.mk (K.iCycles i) (K.toCycleBoundaries i j)
      (K.iCycles_toCycleBoundaries i j)).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel (K.toCycleBoundariesIsKernel i j hj)
  mono_f := inferInstance
  epi_g := K.epi_toCycleBoundaries i j hi

/-- Actual projective homology and boundary objects construct the two
canonical native split rows of the original complex. The actual neighbour
graph is given by an index permutation; all original differentials and
kernel/cokernel maps are retained. -/
def canonicalSplitCycleRows (e : ι ≃ ι) (he : ∀ i j, c.Rel i j ↔ e i = j)
    (hH : ∀ i, Projective (K.homology i))
    (hB : ∀ i, Projective (kernel (K.homologyπ i))) : SplitCycleRows K e := by
  have h₁ (i : ι) :
      (ShortComplex.mk (kernel.ι (K.homologyπ i)) (K.homologyπ i)
        (kernel.condition (K.homologyπ i))).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact (K.homologyπ i)
      mono_f := inferInstance
      epi_g := inferInstance }
  have h₂ (i : ι) :
      (ShortComplex.mk (K.iCycles i) (K.toCycleBoundaries i (e i))
        (K.iCycles_toCycleBoundaries i (e i))).ShortExact := by
    have hrel : c.Rel i (e i) := (he i (e i)).mpr rfl
    exact K.shortExact_iCycles_toCycleBoundaries i (e i)
      (c.prev_eq' hrel) (c.next_eq' hrel)
  refine
    { B := fun i => kernel (K.homologyπ i)
      Z := fun i => K.cycles i
      H := fun i => K.homology i
      b := fun i => kernel.ι (K.homologyπ i)
      p := fun i => K.homologyπ i
      z := fun i => K.iCycles i
      d := fun i => K.toCycleBoundaries i (e i)
      bp := fun i => kernel.condition (K.homologyπ i)
      zd := fun i => K.iCycles_toCycleBoundaries i (e i)
      splitting₁ := ?_
      splitting₂ := ?_
      differential_eq := fun i => (K.toCycleBoundaries_comp_iCycles i (e i)).symm
      rel_iff := he }
  · intro i
    letI := hH i
    exact (h₁ i).splittingOfProjective
  · intro i
    letI := hB (e i)
    exact (h₂ i).splittingOfProjective

/-- The actual canonical split rows exhibit a native homotopy equivalence
from the original complex to its own zero-differential homology family. -/
def canonicalHomotopyModel (e : ι ≃ ι) (he : ∀ i j, c.Rel i j ↔ e i = j)
    (hH : ∀ i, Projective (K.homology i))
    (hB : ∀ i, Projective (kernel (K.homologyπ i))) :
    HomotopyEquiv K (zeroDifferentialModel (fun i => K.homology i) c) :=
  (K.canonicalSplitCycleRows e he hH hB).homotopyEquiv

end HomologicalComplex
