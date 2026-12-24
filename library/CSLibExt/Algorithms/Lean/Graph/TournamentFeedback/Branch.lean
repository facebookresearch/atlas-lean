/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

/-!
# Branch on a vertex of a surviving obstruction

The bounded search tries the vertices of the first unhit obstruction, erasing every
obstruction hit by its choice. Each recursive call spends one unit. For tournaments
the generated obstructions have three entries, hence every search node has at most
three children. Iterative deepening returns the first feasible budget's witness.
-/

public section

namespace Cslib.Algorithms.Lean.TournamentFeedback

open Finset
variable {α : Type*} [DecidableEq α]

/-- **Hit each listed obstruction.** A vertex subset must contain a member of every
list; the empty family is vacuously hit. An empty obstruction cannot be hit.

Source: triangle covering formulation of M. Mnich, V. Vassilevska Williams and L. A. Végh, *A
7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015), [Prop.
2.1, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3), used here for general finite lists. -/
@[expose] def Hits (L : List (List α)) (D : Finset α) := ∀ B ∈ L, ∃ x ∈ B, x ∈ D

private def remaining (L : List (List α)) (x : α) := L.filter (fun B => decide (x ∉ B))

/-- **Budgeted obstruction search.** If an obstruction remains, try selecting each of
its vertices. Remove all obstructions it hits and continue with one less deletion. The
first successful branch returns actual original labels; failure is distinct from an
empty valid deletion.

Source: branching derived here from the triangle characterization of M. Mnich, V. Vassilevska
Williams and L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*,
arXiv:1511.01137v1 (2015), [Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
def bounded : ℕ → List (List α) → Option (Finset α)
  | _, [] => some ∅
  | 0, _::_ => none
  | k+1, B::L => B.findSome? fun x => (bounded k (remaining L x)).map (insert x)

/-- **Sound budgeted deletion.** Every returned set hits all obstructions within budget.
It lies in any carrier containing these obstructions, so an isolate that appears nowhere
is never needed by the algorithm.

Source: witness invariant proved here for the covering problem in M. Mnich, V. Vassilevska
Williams and L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*,
arXiv:1511.01137v1 (2015), [Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem bounded_sound (k) (L : List (List α)) {D : Finset α} (ret : bounded k L = some D) :
    D.card ≤ k ∧ Hits L D ∧ ∀ V : Finset α, (∀ B ∈ L, ∀ x ∈ B, x ∈ V) → D ⊆ V := by
  induction k generalizing L D with
  | zero => cases L with
    | nil => obtain rfl := Option.some.inj ret; simp [Hits]
    | cons => cases ret
  | succ k ih => cases L with
    | nil => obtain rfl := Option.some.inj ret; simp [Hits]
    | cons B L =>
      obtain ⟨x,xb,ok⟩ := List.exists_of_findSome?_eq_some ret
      obtain ⟨S,found,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨small,hit,sub⟩ := ih _ found
      refine ⟨(card_insert_le ..).trans (Nat.succ_le_succ small),?_,?_⟩
      · intro C m; rcases List.mem_cons.mp m with rfl | old
        · exact ⟨x,xb,mem_insert_self ..⟩
        · by_cases xc : x ∈ C
          · exact ⟨x,xc,mem_insert_self ..⟩
          · obtain ⟨y,yc,ys⟩ := hit C (List.mem_filter.mpr ⟨old,decide_eq_true xc⟩)
            exact ⟨y,yc,mem_insert_of_mem ys⟩
      · intro V all; exact insert_subset (all B (.head _) x xb) (sub V (fun C m =>
          all C (.tail _ (List.mem_filter.mp m).1)))

/-- **Search succeeds exactly when a transversal fits.** Completeness follows by
following a vertex of the first obstruction chosen by an arbitrary feasible competitor
and erasing it from that competitor for the recursive call.

Source: proved here from the covering formulation of M. Mnich, V. Vassilevska Williams and L. A.
Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*, arXiv:1511.01137v1 (2015),
[Prop. 2.1, p. 3](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem bounded_iff (k) (L : List (List α)) : (bounded k L).isSome ↔
    ∃ D : Finset α, D.card ≤ k ∧ Hits L D := by
  constructor
  · intro yes; obtain ⟨D,ret⟩ := Option.isSome_iff_exists.mp yes
    have h := bounded_sound _ _ ret; exact ⟨D,h.1,h.2.1⟩
  · rintro ⟨D,size,hit⟩; induction k generalizing D L with
    | zero => have eq := card_eq_zero.mp (show D.card = 0 by omega); subst D; cases L with
              | nil => rfl
              | cons B L => obtain ⟨_,_,bad⟩ := hit B (.head _); exact (notMem_empty _ bad).elim
    | succ k ih => cases L with
      | nil => rfl
      | cons B L =>
        obtain ⟨x,xb,xd⟩ := hit B (.head _); apply List.findSome?_isSome_iff.mpr
        refine ⟨x,xb,?_⟩; simp only [Option.isSome_map]
        apply ih (remaining L x) (D.erase x) (by rw [card_erase_of_mem xd]; omega)
        intro C mc; obtain ⟨old,absent⟩ := List.mem_filter.mp mc
        obtain ⟨y,yc,yd⟩ := hit C (.tail _ old); refine ⟨y,yc,mem_erase.mpr ⟨?_,yd⟩⟩
        rintro rfl; exact of_decide_eq_true absent yc

/-- **First feasible budget, up to a supplied maximum.** Smaller budgets are tried
before larger ones. A success carries a minimum-cardinality transversal even among
competitors that need not fit the supplied budget.

Source: iterative deepening is applied here to the covering characterization in M. Mnich, V.
Vassilevska Williams and L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in
Tournaments*, arXiv:1511.01137v1 (2015), [Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
def minimumUpTo (L : List (List α)) : ℕ → Option (Finset α)
  | 0 => bounded 0 L
  | k+1 => minimumUpTo L k <|> bounded (k+1) L

/-- **Least-size witness from iterative deepening.** On success the deletion hits every
obstruction and is no larger than any transversal. On failure none fits the budget.

Source: exact search proof here for the triangle-hitting formulation in M. Mnich, V. Vassilevska
Williams and L. A. Végh, *A 7/3-Approximation for Feedback Vertex Sets in Tournaments*,
arXiv:1511.01137v1 (2015), [Prop. 2.1](https://arxiv.org/pdf/1511.01137v1#page=3). -/
theorem minimumUpTo_spec (L : List (List α)) (k) :
    (∀ D, minimumUpTo L k = some D → Hits L D ∧ D.card ≤ k ∧
      (∀ X : Finset α, Hits L X → D.card ≤ X.card) ∧
      ∀ V : Finset α, (∀ B ∈ L, ∀ x ∈ B, x ∈ V) → D ⊆ V) ∧
    ((minimumUpTo L k).isSome ↔ ∃ X : Finset α, X.card ≤ k ∧ Hits L X) := by
  induction k with
  | zero =>
    refine ⟨?_,bounded_iff ..⟩; intro D ret; obtain ⟨s,hit,sub⟩ := bounded_sound 0 L ret
    exact ⟨hit,s,fun _ _ => s.trans (Nat.zero_le _),sub⟩
  | succ k ih =>
    cases prev : minimumUpTo L k with
    | some X =>
      obtain ⟨hit,size,best,sub⟩ := ih.1 X prev
      simp only [minimumUpTo,prev]
      exact ⟨fun D eq => Option.some.inj eq ▸ ⟨hit,by omega,best,sub⟩,
        ⟨fun _ => ⟨X,by omega,hit⟩,fun _ => rfl⟩⟩
    | none =>
      simp only [minimumUpTo,prev]; refine ⟨?_,bounded_iff ..⟩
      intro D found; obtain ⟨s,hit,sub⟩ := bounded_sound _ _ found
      refine ⟨hit,s,?_,sub⟩; intro X hx; by_contra! better
      have available := ih.2.mpr ⟨X,by omega,hx⟩; simp [prev] at available

end Cslib.Algorithms.Lean.TournamentFeedback
