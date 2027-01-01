/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.SimplyReducible.Cost

open CategoryTheory MonoidalCategory BurnsidePaqb SimplyReducible

variable {G : Type} [Group G] [Fintype G] (S : Subgroup G)

example (i : Sector S 1) :
    ∑ k : Sector S 1, incidence (rep (Irr.triv G)) i k * incidence (rep (Irr.triv G)) i k ≤ 1 := by
  classical
  have hc (t : Irr G) (ht : t ≠ Irr.triv G)
      (h : pair (contr (rep (Irr.triv G)) ⊗ rep (Irr.triv G)) (rep t) ≠ 0) : False := by
    apply h
    have h0 : pair (rep (Irr.triv G)) (rep t) = 0 := by rw [pair_rep, ite_eq_right (Ne.symm ht)]
    rw [← h0]
    apply pair_congr
    intro g
    simp only [FDRep.char_tensor, Pi.mul_apply, contr, FDRep.char_dual, char_triv, mul_one]
  simpa [deg_triv] using
    (scalar_triv S).cost (m := 1) (by decide) i i (fun t ht h => (hc t ht h).elim)
