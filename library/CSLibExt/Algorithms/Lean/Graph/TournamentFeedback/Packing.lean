/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TournamentFeedback.Obstructions

/-!
# Disjoint lower-bound witnesses for tournament deletion

A maximal family of vertex-disjoint triangles gives two bounds. Every deletion needs at
least one vertex from each packed triangle. Taking *all* packed vertices hits every
triangle, and gives a feasible upper bound for the exact search. Maximal does not mean
maximum, and neither bound is asserted to be the optimum.
-/

public section

namespace Cslib.Algorithms.Lean.TournamentFeedback

open Finset
variable {α : Type*} [DecidableEq α]

private def used (P : List (List α)) := P.flatten.toFinset

/-- **Greedy disjoint packing.** Add a listed obstruction if none of its vertices has
already been used. The order chooses one maximal packing; no maximum-packing premise
is required for the exact optimizer.

Source: elementary bounds here from the triangle-hitting characterization of M. Mnich, V.
Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in
Tournaments*, arXiv:1511.01137v1 (2015), [Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
def packing : List (List α) → List (List α)
  | [] => []
  | B::L => let P := packing L; if Disjoint B.toFinset (used P) then B::P else P

/-- **Packing bounds for nonempty triple obstructions.** Packed lists are input
obstructions, pairwise disjoint, and their union is a transversal. Every transversal
has size at least the number packed. The union has at most three times that size bound.

Source: bounds derived here for directed triangles in M. Mnich, V. Vassilevska Williams and L.
A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1
(2015), [§2 and Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem packing_spec (L : List (List α)) (three : ∀ B ∈ L, B.length = 3) :
    let P := packing L
    P ⊆ L ∧ P.Pairwise (fun B C => Disjoint B.toFinset C.toFinset) ∧ Hits L P.flatten.toFinset ∧
    (∀ D : Finset α, Hits L D → P.length ≤ D.card) ∧ P.flatten.toFinset.card ≤ 3*P.length := by
  have base (L : List (List α)) (three : ∀ B ∈ L, B.length = 3) :
      let P := packing L
      P ⊆ L ∧ P.Pairwise (fun B C => Disjoint B.toFinset C.toFinset) ∧ Hits L (used P) := by
    induction L with
    | nil => simp [packing,Hits]
    | cons B L ih =>
      obtain ⟨sub,sep,hit⟩ := ih (fun C m => three _ (.tail _ m))
      simp only [packing]; split
      next fresh =>
        refine ⟨List.cons_subset_cons _ sub,List.pairwise_cons.mpr ⟨?_,sep⟩,?_⟩
        · intro C m; apply fresh.mono_right; intro x hx
          exact List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨C,m,List.mem_toFinset.mp hx⟩)
        · intro C m; rcases List.mem_cons.mp m with rfl | old
          · obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil C (by
              intro eq; have h := three C (.head _); rw [eq] at h; cases h)
            exact ⟨x,m,by simp [used,m]⟩
          · obtain ⟨x,m,mem⟩ := hit C old
            exact ⟨x,m,by simpa [used] using Or.inr (a := x ∈ B) (List.mem_toFinset.mp mem)⟩
      next shared =>
        refine ⟨fun _ m => .tail _ (sub m),sep,?_⟩
        intro C m; rcases List.mem_cons.mp m with rfl | old
        · obtain ⟨x,m,h⟩ := not_disjoint_iff.mp shared; exact ⟨x,List.mem_toFinset.mp m,h⟩
        · exact hit C old
  obtain ⟨sub,sep,cover⟩ := base L three
  have count (P : List (List α)) (dis : P.Pairwise (fun B C => Disjoint B.toFinset C.toFinset))
      (D : Finset α) (hit : Hits P D) : P.length ≤ D.card := by
    induction P generalizing D with
    | nil => exact Nat.zero_le _
    | cons B P ih =>
      obtain ⟨x,xb,xd⟩ := hit B (.head _); obtain ⟨away,tail⟩ := List.pairwise_cons.mp dis
      have rest := ih tail (D.erase x) (by
        intro C m; obtain ⟨y,yc,yd⟩ := hit C (.tail _ m); refine ⟨y,yc,mem_erase.mpr ⟨?_,yd⟩⟩
        rintro rfl
        exact disjoint_left.mp (away C m) (List.mem_toFinset.mpr xb) (List.mem_toFinset.mpr yc))
      rw [card_erase_of_mem xd] at rest; have pos := card_pos.mpr ⟨x,xd⟩
      simp only [List.length_cons]; omega
  have total (P : List (List α)) (sub : P ⊆ L) : P.flatten.length = 3 * P.length := by
    induction P with
    | nil => rfl
    | cons B P ih =>
      simp [three B (sub (.head _)),ih (fun _ m => sub (.tail _ m)),Nat.mul_succ,Nat.add_comm]
  exact ⟨sub,sep,cover,fun D h => count _ sep D (fun B m => h B (sub m)),
    (List.toFinset_card_le _).trans_eq (total _ sub)⟩

end Cslib.Algorithms.Lean.TournamentFeedback
