/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.Cycle.Join
import Mathlib.Tactic.FinCases

/-! # Tests for joining cycles -/

open MetaMathlibExt Equiv Equiv.Perm

-- A mandatory exchange joins two of three orbits. Either optional exchange can
-- join the third, while taking both would split the result.
example :
    let p : Perm (Fin 6) := swap 0 1 * swap 2 3 * swap 4 5
    let t : Perm (Fin 6) := swap 0 2
    let q : Perm (Fin 6) := swap 1 4 * swap 3 5
    (∃ s : Perm (Fin 6), (∀ x, (s x = x ∧ s (q x) = q x) ∨ (s x = q x ∧ s (q x) = x)) ∧
      (s * (t * p)).IsCycleOn Set.univ) ∧ ¬ (q * (t * p)).IsCycleOn Set.univ := by
  intro p t q
  have hpair : SameCycle.setoid p ≤ Setoid.ker (fun i => i.val / 2) := by
    apply sameCycle_setoid_le_iff.mpr
    change ∀ z : Fin 6, z.val / 2 = (p z).val / 2
    unfold p
    decide
  have hsep (i j : Fin 6) (h : p.SameCycle i j) (hi : t i ≠ i) (hj : t j ≠ j) : i = j := by
    have aux : ∀ a b : Fin 6, a.val / 2 = b.val / 2 → t a ≠ a → t b ≠ b → a = b := by
      unfold t
      decide
    exact aux i j (hpair h) hi hj
  have hq : Function.Involutive q := by
    intro i
    fin_cases i <;> rfl
  constructor
  · apply (exists_isCycleOn_iff_of_separated hsep hq).mpr
    intro r hp ht hq i j
    have all (a : Fin 6) : r 0 a := by
      fin_cases a
      · exact r.refl' 0
      · exact hp 0
      · exact ht 0
      · exact r.trans' (ht 0) (hp 2)
      · exact r.trans' (hp 0) (hq 1)
      · exact r.trans' (r.trans' (hp 0) (hq 1)) (hp 4)
    exact r.trans' (r.symm' (all i)) (all j)
  · intro hc
    have h : SameCycle.setoid (q * (t * p)) ≤
        Setoid.ker (fun i => decide (i = 0 ∨ i = 3 ∨ i = 4)) := by
      apply sameCycle_setoid_le_iff.mpr
      intro z
      fin_cases z <;> rfl
    exact (by decide : true ≠ false) (h (hc.2 (Set.mem_univ 0) (Set.mem_univ 1)))
