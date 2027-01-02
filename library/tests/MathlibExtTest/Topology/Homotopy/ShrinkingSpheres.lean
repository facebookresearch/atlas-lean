/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.ShrinkingSpheres
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Group.BallSphere

open Set Filter Metric ShrinkingSpheres
open scoped Topology unitInterval
noncomputable section

-- One continuous nullhomotopic loop hits an arbitrarily prescribed point on *every* sphere.
-- Taking the outer tips makes it impossible for the loop itself to lie in finitely many petals.
example (u : ℕ → (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : ∃ q : Path origin origin,
    (∀ n, inclusion n (u n) ∈ range q) ∧ q.Homotopic (Path.refl origin) := by
  have rank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]; norm_num
  let _ : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere rank 0 zero_le_one)
  let v (n : ℕ) := PathConnectedSpace.somePath south (u n)
  let a (n : ℕ) := (v n).trans (v n).symm
  let p (n : ℕ) := ((a n).map (inclusion n).continuous).cast
    (inclusion_south n).symm (inclusion_south n).symm
  obtain ⟨q, hq⟩ := ShrinkingTails.path_through (x := origin) (fun _ ↦ origin) p
    (fun U hU ↦ (eventually_spheres hU).mono fun n hn t ↦ hn _)
  refine ⟨q, fun n ↦ ?_, (simply_connected_iff_loops_nullhomotopic.mp simply_connected).2 origin q⟩
  have mem : u n ∈ range (a n) := by
    rw [show range (a n) = _ ∪ _ from Path.trans_range ..]; exact Or.inl (v n).target_mem_range
  obtain ⟨t, ht⟩ := mem; obtain ⟨s, _, hs⟩ := hq n t
  exact ⟨s, hs.trans (congrArg (inclusion n) ht)⟩

-- The ambient geometric coordinates of the outer tips, not only their abstract labels.
example (n : ℕ) : (inclusion n (-south)).val = (2 * radius n) • direction := by
  rw [inclusion_val, show ((-south).val : EuclideanSpace ℝ (Fin 3)) = -south.val from rfl,
    south_val, neg_neg, ← two_smul ℝ, smul_smul, mul_comm]

end
