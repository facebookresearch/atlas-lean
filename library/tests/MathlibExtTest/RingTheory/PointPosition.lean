/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PointPosition
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Point ideals and boundary bidegrees on two projective lines

The affine chart checks the variable order in the two equations. The empty subset gives a
zero quotient, and a generic configuration imposes the rank test on both coordinate axes.
-/

namespace MathlibExtTest.RingTheory.PointPosition

open MvPolynomial MathlibExt.RingTheory.PointPosition
open MathlibExt.RingTheory.MultigradedHilbertSeries

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type*} [Field k]

local notation "Line" => Projectivization k (Fin 2 → k)

private lemma chart_ne_zero (s : k) : ![1, s] ≠ 0 := fun h => one_ne_zero (congrFun h 0)

/-- In the chart $([1:s],[1:t])$, the two equations are $sx_0-x_1$ and $ty_0-y_1$. -/
example (s t : k) :
    (point (Projectivization.mk k ![1, s] (chart_ne_zero s),
      Projectivization.mk k ![1, t] (chart_ne_zero t))).toIdeal =
      Ideal.span {C s * X 0 - X 1, C t * X 2 - X 3} := by
  rw [representative]
  simp

/-- Every bidegree of the quotient for the empty subset has dimension zero. -/
example (i j : ℕ) :
    Module.finrank k (quotientPiece w (vanishing (∅ : Finset (Line × Line))) (deg i j)) = 0 := by
  let I := vanishing (∅ : Finset (Line × Line))
  have : Subsingleton (MvPolynomial (Fin 4) k ⧸ I.toIdeal) :=
    Ideal.Quotient.subsingleton_iff.mpr (by simp [I, vanishing])
  exact Module.finrank_zero_of_subsingleton

/-- For any subset of a configuration in generic position, either degree can be zero. -/
example [IsAlgClosed k] (Z T : Finset (Line × Line)) (hZ : Z.Nonempty) (h : generic Z hZ)
    (hT : T ⊆ Z) (r : ℕ) :
    Module.finrank k (quotientPiece w (vanishing T) (deg 0 r)) = min (r + 1) T.card ∧
    Module.finrank k (quotientPiece w (vanishing T) (deg r 0)) = min (r + 1) T.card := by
  exact ⟨by simpa using h T hT 0 r, by simpa using h T hT r 0⟩

end MathlibExtTest.RingTheory.PointPosition
