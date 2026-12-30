/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.WeightedCount

open CategoryTheory MonoidalCategory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Fintype G]

-- With the trivial subgroup and W trivial, the two sectors coincide.
example (V : FDRep ℂ G) [Simple V]
    (xy : ∀ i j : Irr G, pair (V ⊗ rep i) (rep j) ≤ 1)
    (cost : ∀ i j t : Irr G, t ≠ Irr.triv G → pair (contr V ⊗ V) (rep t) ≠ 0 →
      deg V * pair (rep t ⊗ rep i) (rep j) ≤ deg (rep t)) : deg V ≤ 1 := by
  have hs (U : FDRep ℂ G) : ScalarOn ⊥ 1 U := by
    intro x u
    rw [show (x : G) = 1 from x.property, map_one, Pi.one_apply, one_smul]
    rfl
  by_contra! hd
  refine weightedCount (W := rep (Irr.triv G)) (hs V) (hs _) (fun _ => by simp) hd
    (deg_pos _) ?_ ?_
  · intro i j
    refine le_trans (le_of_eq (pair_congr ?_)) (xy i.val j.val)
    intro g
    simp only [FDRep.char_tensor, Pi.mul_apply, char_triv, mul_one]
  · intro i j t ht h
    simpa only [deg_triv, one_mul] using cost i.val j.val t ht h
