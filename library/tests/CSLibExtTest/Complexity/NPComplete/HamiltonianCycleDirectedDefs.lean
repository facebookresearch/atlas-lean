/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCycleDirectedDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleDirectedInstance) :
    hamiltonianCycleDirectedDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleDirectedFeasible i := by
  simp [hamiltonianCycleDirectedDec, bitDecode_bitEncode]

/-- `DAdj` tests membership of an arc in the list, in the listed direction only. -/
example : DAdj [(0, 1)] 0 1 = true ∧ DAdj [(0, 1)] 1 0 = false := by decide

/-- The directed triangle `0 → 1 → 2 → 0`. -/
private abbrev dtri : HamiltonianCycleDirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The order `0, 1, 2` follows the arcs of the directed triangle and closes up. -/
private theorem dtri_feasible : HamiltonianCycleDirectedFeasible dtri :=
  ⟨[0, 1, 2], by decide, rfl, by decide, by decide⟩

/-- The directed triangle has a directed Hamiltonian cycle: accepted. -/
example : hamiltonianCycleDirectedDec (bitEncode dtri) = true := by
  have hw : WellFormed dtri := by unfold WellFormed; decide
  simp [hamiltonianCycleDirectedDec, bitDecode_bitEncode, hw, dtri_feasible]

/-- A cycle through three vertices is one of their six orders. -/
private theorem perm3 (c : List ℕ) (hn : c.Nodup) (hl : c.length = 3) (hm : ∀ v < 3, v ∈ c) :
    c ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩ <;> simp at hl
  have h0 := hm 0 (by decide)
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rcases h0 with rfl | rfl | rfl <;> rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;> subst_vars <;> simp_all

/-- Direction matters: the transitive triangle `0 → 1`, `1 → 2`, `0 → 2` has no arc out of `2`,
so no order of its vertices closes up: the well-formed instance is rejected. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)]) : HamiltonianCycleDirectedInstance) ∧
    hamiltonianCycleDirectedDec
      (bitEncode ((3, [(0, 1), (1, 2), (0, 2)]) : HamiltonianCycleDirectedInstance)) = false := by
  have h : ¬ HamiltonianCycleDirectedFeasible
      ((3, [(0, 1), (1, 2), (0, 2)]) : HamiltonianCycleDirectedInstance) := by
    rintro ⟨c, hn, hl, hm, hadj⟩
    have key : ∀ p ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]],
        ∃ j < 3, DAdj [(0, 1), (1, 2), (0, 2)] (p.getD j 0) (p.getD ((j + 1) % 3) 0) = false := by
      decide
    obtain ⟨j, hj, hf⟩ := key c (perm3 c hn hl hm)
    have := hadj j hj
    simp_all
  exact ⟨by unfold WellFormed; decide, by simp [hamiltonianCycleDirectedDec, bitDecode_bitEncode,
      h]⟩

/-- The two arcs `0 → 1` and `1 → 0` form a cycle of length two, which is allowed. -/
example : hamiltonianCycleDirectedDec
    (bitEncode ((2, [(0, 1), (1, 0)]) : HamiltonianCycleDirectedInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1), (1, 0)]) : HamiltonianCycleDirectedInstance) := by
    unfold WellFormed; decide
  have hf : HamiltonianCycleDirectedFeasible ((2, [(0, 1), (1,
      0)]) : HamiltonianCycleDirectedInstance) :=
    ⟨[0, 1], by decide, rfl, by decide, by decide⟩
  simp [hamiltonianCycleDirectedDec, bitDecode_bitEncode, hw, hf]

/-- The vertex count must be positive: the empty cycle covers no vertices, but `n = 0` is
malformed. -/
example : HamiltonianCycleDirectedFeasible ((0, []) : HamiltonianCycleDirectedInstance) ∧
    ¬ WellFormed ((0, []) : HamiltonianCycleDirectedInstance) :=
  ⟨⟨[], List.nodup_nil, rfl, fun v hv => absurd hv (Nat.not_lt_zero v), fun j hj =>
    absurd hj (Nat.not_lt_zero j)⟩, fun h => absurd h.1 (lt_irrefl 0)⟩

/-- A repeated arc is malformed, although the directed triangle is still a cycle. -/
example : HamiltonianCycleDirectedFeasible
      ((3, [(0, 1), (0, 1), (1, 2), (2, 0)]) : HamiltonianCycleDirectedInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (0, 1), (1, 2), (2, 0)]) : HamiltonianCycleDirectedInstance) :=
  ⟨⟨[0, 1, 2], by decide, rfl, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A loop is malformed. -/
example : ¬ WellFormed ((1, [(0, 0)]) : HamiltonianCycleDirectedInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCycleDirectedDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleDirectedInstance) [true] = none := rfl
  simp [hamiltonianCycleDirectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleDirected
