/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.GrahamPollak

open SimpleGraph Finset

-- Two bit cuts cover every edge of K₄. They are not a partition: the edge 0--3
-- crosses both cuts. In fact the theorem rules out every two-biclique partition here.
private def leftCut (i : Bool) : Finset (Fin 4) := if i then {0, 2} else {0, 1}
private def rightCut (i : Bool) : Finset (Fin 4) := if i then {1, 3} else {2, 3}

example : (∀ u v : Fin 4, u ≠ v → ∃ i : Bool,
      u ∈ leftCut i ∧ v ∈ rightCut i ∨ v ∈ leftCut i ∧ u ∈ rightCut i) ∧
    (∀ i : Bool, (0 : Fin 4) ∈ leftCut i ∧ (3 : Fin 4) ∈ rightCut i) ∧
    ¬∃ L R : Fin 2 → Finset (Fin 4), (⊤ : SimpleGraph (Fin 4)).IsBicliquePartition L R := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have bound : Fintype.card (Fin 4) - 1 ≤ 2 := (isLeast_bicliquePartition_complete (Fin 4)).2 h
  exact (by decide : ¬(4 - 1 ≤ 2)) bound

-- For a four-cycle a single biclique really suffices, despite its four vertices. The
-- clique lower bound remains valid for noncomplete hosts and is attained in this one.
private def square : SimpleGraph (Fin 4) :=
  .fromRel fun u v => u ∈ leftCut false ∧ v ∈ rightCut false

example : IsLeast {m : ℕ | ∃ L R : Fin m → Finset (Fin 4), square.IsBicliquePartition L R} 1 := by
  constructor
  · refine ⟨fun _ => leftCut false, fun _ => rightCut false, ?_⟩
    refine ⟨fun _ => ⟨⟨0, (by decide : 0 ∈ leftCut false)⟩,
      ⟨3, (by decide : 3 ∈ rightCut false)⟩,
      ?_⟩, ?_⟩
    · intro u hu v hv
      refine (fromRel_adj ..).2 ⟨?_, Or.inl ⟨hu, hv⟩⟩
      rintro rfl
      exact Finset.disjoint_left.mp (by decide : Disjoint (leftCut false) (rightCut false)) hu hv
    · rintro u v ⟨_, hc⟩; exact ⟨0, hc, fun _ _ => Subsingleton.elim ..⟩
  · rintro m ⟨L, R, h⟩
    have adj : square.Adj 0 2 := (fromRel_adj ..).2 ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
    obtain ⟨i, _, _⟩ := h.2 0 2 adj
    exact (Nat.zero_le _).trans_lt i.isLt

-- On one vertex no nonempty biclique is required.
example : ∃ L R : Fin 0 → Finset Unit, (⊤ : SimpleGraph Unit).IsBicliquePartition L R :=
  (isLeast_bicliquePartition_complete Unit).1
