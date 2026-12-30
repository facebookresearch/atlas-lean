/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.Gadget
public import CSLibExt.Complexity.NPComplete.BOneCPGRecognition.EndSearch

/-!
# Anchors take an end of their host

`ContactSystem.one_le_endCount_anchor`: in every contact system of a graph, the host of an anchor
spends an end on the anchor. The kernel checks the search `refute` of the module `EndSearch` for the
graph formed by an anchor and its host. `anchorsFine_cell`: the anchors of the cells are induced
copies of that graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction

/- The edges of the graph formed by an anchor, with the vertices `0, …, 9`, and its host `10`, in an
order that keeps the search `refute` short. -/
def anchorOrder : List (ℕ × ℕ) :=
  [(1, 10), (0, 10), (2, 10), (0, 2), (0, 1), (1, 2), (2, 6), (2, 7), (1, 7), (1, 4), (1, 5),
    (5, 7), (6, 7), (4, 7), (0, 5), (0, 9), (0, 3), (5, 9), (8, 9), (3, 5), (4, 5), (3, 9), (3, 8),
    (3, 4), (6, 8), (3, 6), (4, 6), (4, 8)]

/- Adjacency in the graph of an anchor and its host. -/
def anchorAdj (i j : ℕ) : Bool := anchorOrder.contains (i, j) || anchorOrder.contains (j, i)

private theorem balanced_anchor : balanced 11 (optionTable 11 anchorAdj anchorOrder) = true := by
  decide +kernel

/- The edges of an anchor cannot be covered without an end of the host. -/
private theorem refute_anchor :
    refute 11 (optionTable 11 anchorAdj anchorOrder) 0 1023 1023 = true := by
  decide +kernel

/- The host of an anchor spends an end on the anchor. -/
theorem ContactSystem.one_le_endCount_anchor {V : Type*} {G : SimpleGraph V} (S : ContactSystem G)
    (f : ℕ → V) (hinj : ∀ i < 11, ∀ j < 11, f i = f j → i = j)
    (hadj : ∀ i < 11, ∀ j < 11, G.Adj (f i) (f j) → anchorAdj i j = true)
    (hE : ∀ e ∈ anchorOrder, G.Adj (f e.1) (f e.2)) :
    1 ≤ S.endCount (f '' Set.Iio 10) (f 10) := by
  by_contra! h
  have hlt : ∀ e ∈ anchorOrder, e.1 < 11 ∧ e.2 < 11 := by decide
  have h10 : S.endCount (f '' Set.Iio 11) (f 10) ≤ S.endCount (f '' Set.Iio 10) (f 10) := by
    refine S.endCount_mono ?_
    rintro _ ⟨i, hi, rfl⟩ hne
    have : i ≠ 10 := fun h => hne (h ▸ rfl)
    simp only [Set.mem_Iio] at hi
    exact ⟨i, by simp only [Set.mem_Iio]; omega, rfl⟩
  have hinv : S.SearchInv 11 f anchorOrder ∅ 0 1023 1023 := by
    refine ⟨fun _ _ _ _ p hp => absurd hp (Set.notMem_empty p), fun i hi => ?_⟩
    rw [S.left_empty]
    by_cases hi' : i = 10
    · subst hi'
      omega
    · refine (S.endCount_le_two _ _).trans ?_
      have : ∀ i < 10, 2 ≤ (Nat.testBit 1023 i).toNat + (Nat.testBit 1023 i).toNat := by decide
      exact this i (by omega)
  have := hinv.refute_eq_false hinj hadj
    (fun e he => ⟨(hlt e he).1, (hlt e he).2, hE e he⟩) balanced_anchor
  rw [refute_anchor] at this
  exact Bool.noConfusion this

/- The vertex of a cell that plays the role of the vertex `i` of `anchorOrder`, for the anchor with
host `h` and first vertex `s`. -/
def anchorVertex (h s i : ℕ) : ℕ := if i = 10 then h else s + i

/- The anchors of a cell are induced copies of the graph `anchorOrder`. -/
def anchorsFine (c : Cell) : Bool :=
  c.hosts.zipIdx.all fun h => Nat.blt h.1 17 && Nat.blt h.2 6 &&
    ((List.range 11).all fun i => (List.range 11).all fun j =>
      !c.edges.contains
        (anchorVertex h.1 (17 + 10 * h.2) i, anchorVertex h.1 (17 + 10 * h.2) j) ||
          anchorAdj i j) &&
    anchorOrder.all fun e =>
      c.edges.contains
        (anchorVertex h.1 (17 + 10 * h.2) e.1, anchorVertex h.1 (17 + 10 * h.2) e.2) ||
        c.edges.contains
          (anchorVertex h.1 (17 + 10 * h.2) e.2, anchorVertex h.1 (17 + 10 * h.2) e.1)

theorem anchorsFine_cell (c : Cell) : anchorsFine c = true := by
  rcases c with (b | _ | _ | _ | _ | _) <;> try cases b
  all_goals decide +kernel

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition.Reduction
