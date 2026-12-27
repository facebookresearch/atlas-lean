/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.PolandScheraga
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests of the constrained Poland–Scheraga path sum -/

namespace PolandScheraga

open Real

-- The empty path carries no contact reward.
example (K : ℕ → ℝ) (h : ℝ) : constrainedPartition K h 0 0 = 1 := by
  let p : Path 0 0 := ⟨(Composition.ones 0, Composition.ones 0), rfl⟩
  have hu (c : Composition 0) : c = Composition.ones 0 :=
    Composition.eq_ones_iff_le_length.mpr (Nat.zero_le _)
  have : Subsingleton (Path 0 0) := ⟨fun x y => Subtype.ext (Prod.ext
    ((hu x.val.1).trans (hu y.val.1).symm) ((hu x.val.2).trans (hu y.val.2).symm))⟩
  unfold constrainedPartition renewalMass
  rw [Fintype.sum_subsingleton _ p]
  have : IsEmpty (Fin p.val.1.length) := inferInstanceAs (IsEmpty (Fin 0))
  rw [pathWeight, Finset.prod_of_isEmpty]

-- A path cannot advance on only one strand.
example (K : ℕ → ℝ) (h : ℝ) (M : ℕ) : constrainedPartition K h 0 (M + 1) = 0 := by
  have : IsEmpty (Path 0 (M + 1)) := ⟨fun p => by
    have hz := p.val.1.length_eq_zero.mpr rfl
    rw [p.property, p.val.2.length_eq_zero] at hz
    exact Nat.succ_ne_zero _ hz⟩
  rw [constrainedPartition, renewalMass, Fintype.sum_empty]

-- A single contact at (1,3) uses K(4), not K(3), and the tilt acts on the first coordinate.
example (K : ℕ → ℝ) (h b : ℝ) :
    renewalMass (tiltedKernel K h b) 1 3 = K 4 * exp (h - b) ∧
      constrainedPartition K h 1 3 = K 4 * exp h := by
  suffices hs : renewalMass (tiltedKernel K h b) 1 3 = K 4 * exp (h - b) by
    refine ⟨hs, ?_⟩
    rw [constrainedPartition_eq_exp_mul_renewalMass K h b, hs, Nat.cast_one, one_mul,
      mul_left_comm, ← exp_add, add_sub_cancel]
  let p : Path 1 3 := ⟨(Composition.single 1 (by decide), Composition.single 3 (by decide)), rfl⟩
  have hu (q : Path 1 3) : q = p := by
    have h1 : q.val.1.length = 1 :=
      le_antisymm q.val.1.length_le (q.val.1.length_pos_of_pos (by decide))
    exact Subtype.ext (Prod.ext ((Composition.eq_single_iff_length (by decide : 0 < 1)).mpr h1)
      ((Composition.eq_single_iff_length (by decide : 0 < 3)).mpr (q.property.symm.trans h1)))
  have : Subsingleton (Path 1 3) := ⟨fun x y => (hu x).trans (hu y).symm⟩
  rw [renewalMass, Fintype.sum_subsingleton _ p, pathWeight]
  change (∏ i : Fin 1, tiltedKernel K h b (p.step i)) = _
  rw [Fin.prod_univ_one]
  change K 4 * exp (h - (1 : ℕ) * b) = _
  rw [Nat.cast_one, one_mul]

-- Two unequal increments (1,3) and (2,1) must be paired in order.
example (K : ℕ → ℝ) (h b : ℝ) :
    let p : Path 3 4 := ⟨(⟨[1, 2], by simp, rfl⟩, ⟨[3, 1], by simp, rfl⟩), rfl⟩
    pathWeight (tiltedKernel K h b) p =
      K 4 * exp (h - b) * (K 3 * exp (h - 2 * b)) := by
  intro p
  change (∏ i : Fin 2, tiltedKernel K h b (p.step i)) = _
  rw [Fin.prod_univ_two]
  change K 4 * exp (h - (1 : ℕ) * b) * (K 3 * exp (h - (2 : ℕ) * b)) = _
  simp

end PolandScheraga
