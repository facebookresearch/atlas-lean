/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Cycle short-exact steps in an exact cochain tail

If a cochain complex is exact in degree `i+1`, its differential induces the
short exact sequence `0 → cycles i → X i → cycles (i+1) → 0`. The kernel is
inherited from the differential through the next cycle inclusion, and
surjectivity follows from the exactness of the short complex in degree
`i+1`. No boundedness or injectivity of the containing complex is required.
-/

@[expose] public noncomputable section

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The current cycle inclusion followed by the differential's next-cycle
lift is zero, as read through the next cycle inclusion. -/
theorem iCycles_toCycles_succ_zero (I : CochainComplex C ℤ) (i : ℤ) :
    I.iCycles i ≫ I.toCycles i (i+1) = 0 := by
  rw [← cancel_mono (I.iCycles (i+1)), Category.assoc, I.toCycles_i,
    I.iCycles_d, Limits.zero_comp]

/-- Exactness in the next degree makes the differential's next-cycle lift
epic, using the short-complex cycle identification. -/
theorem epi_toCycles_succ_of_exactAt (I : CochainComplex C ℤ) (i : ℤ)
    (hI : I.ExactAt (i+1)) : Epi (I.toCycles i (i+1)) := by
  have hS := (HomologicalComplex.exactAt_iff' I i (i+1) (i+2)
    (by simp) (by simp)).1 hI
  let e := I.cyclesIsoSc' i (i+1) (i+2) (by simp) (by simp)
  letI := hS.epi_toCycles
  have hcomp : Epi (I.toCycles i (i+1) ≫ e.hom) := by
    dsimp only [e]
    rw [I.toCycles_cyclesIsoSc'_hom]
    infer_instance
  exact (epi_comp_iff_of_isIso (I.toCycles i (i+1)) e.hom).1 hcomp

/-- An exact cochain tail has the cycle short-exact step, whose middle
object is the term of the complex. -/
theorem cycleStep_shortExact_of_exactAt (I : CochainComplex C ℤ) (i : ℤ)
    (hI : I.ExactAt (i+1)) :
    (ShortComplex.mk (I.iCycles i) (I.toCycles i (i+1))
      (I.iCycles_toCycles_succ_zero i)).ShortExact := by
  let S := ShortComplex.mk (I.iCycles i) (I.toCycles i (i+1))
    (I.iCycles_toCycles_succ_zero i)
  have hk := isKernelOfComp (I.iCycles (i+1)) (I.d i (i+1))
    (I.cyclesIsKernel i (i+1) (by simp))
    (I.iCycles_toCycles_succ_zero i) (I.toCycles_i i (i+1))
  letI := I.epi_toCycles_succ_of_exactAt i hI
  exact { exact := S.exact_of_f_is_kernel hk }

end CochainComplex
