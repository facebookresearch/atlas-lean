/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathlibExt.Analysis.PDE.ZeroBoundarySobolev

/-! # Regression tests for zero-boundary Sobolev spaces

Check the norm at the endpoint `p = 1`, membership of a nonzero smooth test function on
`ℝ⁰`, and the integral formula for the negative-order dual action.
-/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.ZeroBoundarySobolev
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- The Sobolev norm of the bundled zero is zero at `p = 1` on the empty open set.
example : ‖(0 : SobolevZero 2 1 (⊥ : TopologicalSpace.Opens (E 1))
    (by decide) le_rfl (by simp))‖ = 0 := norm_zero

-- The constant one on the one-point space `ℝ⁰` is a nonzero compactly supported test function.
example : MemSobolevZeroOn 1 1 (⊤ : TopologicalSpace.Opens (E 0))
    le_rfl le_rfl (by simp) (1 : E 0 → ℝ) := by
  let U : TopologicalSpace.Opens (E 0) := ⊤
  let φ : E 0 → ℝ := 1
  let : Subsingleton (E 0) := ⟨fun x y => by ext i; exact Fin.elim0 i⟩
  have hφ : IsTestFunctionOn (U : Set (E 0)) φ :=
    ⟨contDiff_const, (Set.toFinite _).isCompact, Set.subset_univ _⟩
  have hLp : MemLp φ 1 (volume.restrict (U : Set (E 0))) :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have hIndices : multiIndices 0 1 = {0} := by
    ext m
    have hm : m = 0 := funext fun i => Fin.elim0 i
    subst m
    simp [multiIndices]
    exact Subsingleton.elim _ _
  refine ⟨⟨hLp, ?_⟩, fun ε hε => ⟨φ, hφ, ?_⟩⟩
  · change sobolevNorm 1 1 U φ < ⊤
    rw [sobolevNorm, hIndices, Finset.sum_singleton]
    have hloc := locallyIntegrableOn_of_locallyIntegrable_restrict (hLp.locallyIntegrable le_rfl)
    exact (iInf₂_le φ ⟨hLp.aestronglyMeasurable, isWeakDerivOn_zero_self hloc⟩).trans_lt
      hLp.eLpNorm_lt_top
  · change sobolevNorm 1 1 U (φ - φ) < ε
    simpa only [sub_self, sobolevNorm_zero] using hε

-- The dual action uses the real Lebesgue pairing, also on a zero-dimensional domain.
example (U : TopologicalSpace.Opens (E 0))
    (g : Lp ℝ (ENNReal.conjExponent 2) (volume.restrict (U : Set (E 0))))
    (v : SobolevZero 1 2 U le_rfl (by norm_num) (by simp)) :
    sobolevDualOfLp (p := 2) (U := U) (by norm_num) (by simp) g v =
      ∫ x in (U : Set (E 0)), g x * v.1 x :=
  sobolevDualOfLp_apply (by norm_num) (by simp) g v
