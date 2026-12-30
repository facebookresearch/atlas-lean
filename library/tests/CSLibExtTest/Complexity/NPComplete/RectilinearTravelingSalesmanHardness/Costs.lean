/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Costs

/-! # Tests for the tight tour bound -/

open Equiv Equiv.Perm MetaMathlibExt.Complexity.NPComplete
open RectilinearTravelingSalesman
open GeometricTravelingSalesman (point)

-- A two-point tour uses the same distance twice, including the return from the second point.
example : RectilinearTravelingSalesmanFeasible ([((0, 1), (0, 0)), ((0, 0), (2, 0))], 6) := by
  let P := [((0, 1), (0, 0)), ((0, 0), (2, 0))]
  let r : Fin P.length → ℕ := fun i => i.val + 1
  change RectilinearTravelingSalesmanFeasible (P, 2 * ∑ i, r i)
  apply (feasible_iff_tight_cycle P (by decide +revert) r (by decide +revert)).mpr
  refine ⟨swap 0 1, ?_, ?_⟩
  · have h : ({0, 1} : Set (Fin 2)) = Set.univ := Set.eq_univ_of_forall (by decide)
    rw [← h]
    exact isCycleOn_swap
  · decide +revert

-- Two separated pairs have a tight cycle cover. Neither pair can reach the other.
private abbrev pairs : List ((ℕ × ℕ) × ℕ × ℕ) :=
  [((0, 0), (0, 0)), ((2, 0), (0, 0)), ((8, 0), (0, 0)), ((10, 0), (0, 0))]

example : ¬ RectilinearTravelingSalesmanFeasible (pairs, 8) := by
  have h := feasible_iff_tight_cycle pairs (by decide) (fun _ => 1) (by decide)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  intro ht
  obtain ⟨s, hs, he⟩ := h.mp ht
  have closed : ∀ i j : Fin pairs.length, i.val < 2 →
      rectilinearDist (point (pairs.get i)) (point (pairs.get j)) = 1 + 1 →
        j.val < 2 := by decide
  have small (n : ℕ) : ((s ^ n) 0).val < 2 := by
    induction n with
    | zero => rw [pow_zero, Perm.one_apply]; decide
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact closed _ _ ih (he _)
  obtain ⟨n, hn⟩ := (hs.2 (Set.mem_univ 0) (Set.mem_univ 2)).exists_nat_pow_eq
  have hlt := small n
  rw [hn] at hlt
  exact (by decide : ¬ (2 : Fin pairs.length).val < 2) hlt
