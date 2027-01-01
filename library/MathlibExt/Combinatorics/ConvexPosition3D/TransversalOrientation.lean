/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orientation of a transversal

The determinant with a leading column of ones does not vanish on an affinely independent
simplex. It consequently has constant sign on a convex family of independent transversals.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

/-- **Augmented simplex determinant.** For $d+1$ ordered points of $\mathbb R^d$, this is the
determinant of the square matrix whose $i$th row consists of $1$ followed by the coordinates of
point $i$. -/
@[expose] public noncomputable def augmentedDet {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Matrix.of fun i ↦ Fin.cons 1 (p i).ofLp).det

/-- **An independent simplex has nonzero augmented determinant.** If the $d+1$ ordered points
of a simplex in $\mathbb R^d$ are affinely independent, their determinant with a leading unit
column is nonzero. -/
public theorem augmentedDet_ne_zero {d : ℕ} {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hp : AffineIndependent ℝ p) : augmentedDet p ≠ 0 := by
  let M := Matrix.of fun i ↦ Fin.cons 1 (p i).ofLp
  apply IsUnit.ne_zero ((M.isUnit_iff_isUnit_det).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp ?_))
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  have hi := hp.map' (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.toAffineMap
    (EuclideanSpace.equiv (Fin d) ℝ).injective
  apply fun i ↦ affineIndependent_iff.mp hi Finset.univ w ?_ ?_ i (Finset.mem_univ i)
  · simpa [M, Finset.sum_apply] using congrFun hw 0
  · ext j
    simpa [M, Finset.sum_apply] using congrFun hw j.succ

private theorem augmentedDet_continuous (d : ℕ) : Continuous (@augmentedDet d) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · exact continuous_const
  · change Continuous fun p : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ (p i).ofLp l
    exact (continuous_apply l).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
      (continuous_apply i))

/-- **Orientation is constant on independent convex transversals.** Let $C_0,\ldots,C_d$ be
convex subsets of $\mathbb R^d$. If every selection $p_i\in C_i$ is affinely independent,
then the augmented determinants of any two such selections have the same strict sign. -/
public theorem augmentedDet_pos_iff_of_convex_transversals {d : ℕ}
    (C : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d))) (hC : ∀ i, Convex ℝ (C i))
    (hi : ∀ p, (∀ i, p i ∈ C i) → AffineIndependent ℝ p)
    {p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hp : ∀ i, p i ∈ C i) (hq : ∀ i, q i ∈ C i) :
    0 < augmentedDet p ↔ 0 < augmentedDet q := by
  let U := Set.univ.pi C
  have hU : Convex ℝ U := convex_pi fun i _ ↦ hC i
  have pos {a b : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (ha : a ∈ U) (hb : b ∈ U)
      (hpos : 0 < augmentedDet a) : 0 < augmentedDet b := by
    by_contra! hle
    obtain ⟨z, hz, hz0⟩ := hU.isPreconnected.intermediate_value hb ha
      (augmentedDet_continuous d).continuousOn (show 0 ∈ Icc _ _ from ⟨hle, hpos.le⟩)
    exact augmentedDet_ne_zero (hi z (fun i ↦ hz i (mem_univ i))) hz0
  exact ⟨pos (fun i _ ↦ hp i) (fun i _ ↦ hq i), pos (fun i _ ↦ hq i) (fun i _ ↦ hp i)⟩

end MathlibExt.Combinatorics.ConvexPosition3D
