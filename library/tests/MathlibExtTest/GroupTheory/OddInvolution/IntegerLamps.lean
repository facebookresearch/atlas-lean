/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OddInvolution.IntegerLamps
import Mathlib.Algebra.Group.PUnit

open MathlibExt.GroupTheory.OddInvolution

-- The order of the two inputs matters even over a one-point group.
example :
    let a : Lamps Unit ℤ := ⟨1, fun _ => 1, 0, 0⟩
    let b : Lamps Unit ℤ := ⟨1, 0, fun _ => 1, 0⟩
    (a * b).t = 1 ∧ (b * a).t = 0 := by
  simp [dotProduct, shift]
  rfl

-- Modulo two, squaring a generator can retain a nonzero central coordinate.
example :
    let μ := mark (P := Unit) (fun _ => 1) (fun _ _ => (1 : ZMod 2)) (fun _ _ => 1)
    (μ threeSquares).t = 1 := by
  simp [mark, threeSquares, pow_two, dotProduct, shift]
  decide

-- At the first forced power, the system still has at most one equation.
example :
    ∃ (J : Type) (_ : Fintype J) (d : (Fin 3 → Unit → ℤ) →ₗ[ℤ] (J → ℤ)),
      Fintype.card J ≤ 1 ∧ ∀ x, d x = 0 →
        (mark (P := Unit) (fun _ => 1) (fun i a => (x i a : ZMod 2))
          (fun i a => (x i a : ZMod 2)) threeSquares) ^ 2 = 1 := by
  obtain ⟨J, _, d, hd, h⟩ := exists_constraints (P := Unit) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) 1 (by simp) (by simp) (by simp) (by
      intro i _
      right
      intro _ _ _ _ _ _ _
      simp)
  simp only [Fintype.card_unit] at hd
  exact ⟨J, inferInstance, d, by omega, fun x hx => (h x x hx hx _ (Or.inl rfl)).1⟩
