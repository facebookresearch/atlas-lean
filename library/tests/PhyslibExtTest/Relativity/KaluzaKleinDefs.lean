/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Relativity.KaluzaKleinDefs
import Mathlib.Tactic.NormNum

/-! # Component and boundary checks for the Kaluza–Klein definitions -/

open KaluzaKlein
open scoped ContDiff Manifold

local notation "I₄" => 𝓘(ℝ, Coord 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 4) M] [IsManifold I₄ ∞ M]

-- The lifted metric has the components of `g + φ²(dy + A)²`.
example (d : Fields) (x : Coord 4) (y : ℝ) (i j : Fin 4) :
    let G := d.lifted (Fin.snoc x y)
    G i.castSucc j.castSucc = d.g x i j + d.φ x ^ 2 * d.A x i * d.A x j ∧
    G i.castSucc (Fin.last 4) = d.φ x ^ 2 * d.A x i ∧
    G (Fin.last 4) (Fin.last 4) = d.φ x ^ 2 := by
  simp only [Fields.lifted, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply,
    mul_one, zero_add, and_self]

example (d : Fields) (x : Coord 4) (i j : Fin 4) : d.curvature x i j = -d.curvature x j i :=
  (neg_sub _ _).symm

example (d : Data M) (p : M) : d.φ p ≠ 0 := ne_of_gt (d.positive p)

-- Non-symmetric perturbations are not tests.
example (h : Fields) (U : Set (Coord 4)) (u : Coord 4) (hne : h.g u 0 1 ≠ h.g u 1 0) :
    ¬ h.Test U := fun ht => hne (ht.2.2.2 u 0 1)

-- Dropping the scalar equation in the constant-radius case would lose this constraint.
example (d : Fields) (x : Coord 4) (h : d.Reduced x) (hφ : d.φ x = 1) (hw : d.wave x = 0) :
    d.contraction x = 0 := by
  have he := h.2.2
  rw [hw, hφ, one_pow, one_mul] at he
  exact (div_eq_zero_iff.mp he.symm).resolve_right (by norm_num)
