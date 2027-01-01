/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.SuslinNucleus

/-! # Tests for Suslin schemes and their nuclei -/

open SuslinNucleus

-- A word of length two contains the first and second letters in that order.
example (z : Branch) : (initial z 2).2 (0 : Fin 2) = z 1 ∧
    (initial z 2).2 (1 : Fin 2) = z 2 := ⟨rfl, rfl⟩

-- Agreement at the first position is not enough.
example : ¬IsPrefix (initial id 2) (fun _ => 1) := by
  intro h
  exact (by decide : (2 : ℕ+) ≠ 1) (h ⟨1, by decide⟩)

-- Use only singleton sets. Neither the full set nor the empty set is in the family of values,
-- but each is a nucleus.
example : let P := Set.range fun b : Bool => ({b} : Set Bool)
    Set.univ ∈ family P ∧ ∅ ∈ family P := by
  intro P
  obtain ⟨-, -, hN, hF⟩ := rules P ⟨{true}, true, rfl⟩
  constructor
  · -- Pick the singleton by the first letter. Each branch keeps its singleton at every length.
    let S : Scheme P := fun s => ⟨_, decide ((s.2 ⟨0, s.1.pos⟩).val = 1), rfl⟩
    refine (hF _).mpr ⟨S, ?_⟩
    rw [(hN S).2, eq_comm, Set.eq_univ_iff_forall]
    simp only [Set.mem_iUnion, Set.mem_iInter]
    rintro (_ | _)
    · exact ⟨fun _ => 2, fun _ => rfl⟩
    · exact ⟨fun _ => 1, fun _ => rfl⟩
  · -- Pick by length instead. The values at lengths one and two are disjoint on every branch.
    let S : Scheme P := fun s => ⟨_, decide (s.1.val = 1), rfl⟩
    refine (hF _).mpr ⟨S, ?_⟩
    rw [(hN S).2, eq_comm, Set.eq_empty_iff_forall_notMem]
    simp only [Set.mem_iUnion, Set.mem_iInter]
    rintro b ⟨z, hz⟩
    exact (by decide : true ≠ false) ((show b = true from hz 1).symm.trans (hz 2))
