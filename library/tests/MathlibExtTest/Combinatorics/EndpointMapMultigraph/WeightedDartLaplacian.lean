/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for the weighted dart Laplacian
-/

namespace EndpointMapMultigraphWeightedDartLaplacianTest

open EndpointMapMultigraph Matrix SimpleGraph

#check @laplacian_dart_apply
#check @laplacian_dart_eq_diagonal_sub
#check @posSemidef_laplacian_dart
#check @laplacian_dart_mulVec_eq_zero_iff
#check @rank_laplacian_dart_add_card_connectedComponent
#check @ker_mulVecLin_laplacian_dart

/-- Components of the edgeless graph are its vertices. -/
private theorem natCard_connectedComponent_bot {V : Type*} :
    Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V :=
  (Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
    ⟨fun _ _ h => reachable_bot.1 (ConnectedComponent.exact h),
      fun c => c.ind fun v => ⟨v, rfl⟩⟩)).symm

/-- `G_+ = G` when every edge of `G` has positive weight. -/
example {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    G.deleteEdges {e | w e ≤ 0} = G :=
  deleteEdges_eq_self.2 (Set.disjoint_left.2 fun e he he' => not_le.2 (hw e he) he')

/-- (a) `K₂` with one weight-`0` edge: `L = 0`. -/
example : laplacian (fun d : (⊤ : SimpleGraph (Fin 2)).Dart => d.fst) (fun d => d.snd)
    (fun d => (0 : Sym2 (Fin 2) → ℝ) d.edge / 2) = 0 := by
  rw [laplacian_dart_eq_diagonal_sub]
  ext i j
  simp

/-- (a) ... `G_+` has two components, so the rank is `0` and the nullity `2`. -/
example : Nat.card ((⊤ : SimpleGraph (Fin 2)).deleteEdges
      {e | (0 : Sym2 (Fin 2) → ℝ) e ≤ 0}).ConnectedComponent = 2 ∧
    (laplacian (fun d : (⊤ : SimpleGraph (Fin 2)).Dart => d.fst) (fun d => d.snd)
      (fun d => (0 : Sym2 (Fin 2) → ℝ) d.edge / 2)).rank = 0 := by
  have hbot : (⊤ : SimpleGraph (Fin 2)).deleteEdges {e | (0 : Sym2 (Fin 2) → ℝ) e ≤ 0} = ⊥ := by
    ext u v
    simp
  have hc : Nat.card ((⊤ : SimpleGraph (Fin 2)).deleteEdges
      {e | (0 : Sym2 (Fin 2) → ℝ) e ≤ 0}).ConnectedComponent = 2 := by
    rw [hbot, natCard_connectedComponent_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h := rank_laplacian_dart_add_card_connectedComponent (⊤ : SimpleGraph (Fin 2))
    (w := 0) (fun _ _ => le_rfl)
  rw [hc, Fintype.card_fin] at h
  exact ⟨hc, by omega⟩

/-- (b) The path `P₃` with weights `1, 2` has rank `2` (nullity `1`). -/
example : (laplacian (fun d : (pathGraph 3).Dart => d.fst) (fun d => d.snd)
    (fun d => (fun e => if e = s(1, 2) then (2 : ℝ) else 1) d.edge / 2)).rank = 2 := by
  have hpos : ∀ e ∈ (pathGraph 3).edgeSet,
      0 < (fun e : Sym2 (Fin 3) => if e = s(1, 2) then (2 : ℝ) else 1) e := fun e _ => by
    dsimp only
    split_ifs <;> norm_num
  have h := rank_laplacian_dart_add_card_connectedComponent (pathGraph 3)
    (w := fun e => if e = s(1, 2) then (2 : ℝ) else 1) (fun e he => (hpos e he).le)
  rw [deleteEdges_eq_self.2 (Set.disjoint_left.2 fun e he he' => not_le.2 (hpos e he) he'),
    card_connectedComponent_eq_one_iff.2 (connected_pathGraph_add_one 2), Fintype.card_fin] at h
  beta_reduce at h ⊢
  omega

/-- (c) The `0/1` edge indicator recovers Mathlib's `lapMatrix`. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
      (fun d => (fun e => if e ∈ G.edgeSet then (1 : ℝ) else 0) d.edge / 2) = G.lapMatrix ℝ := by
  rw [← laplacian_dart_eq_lapMatrix]
  congr 1
  funext d
  simp [d.edge_mem]

/-- (d) Empty vertex type: rank `0` and no components, with no nonemptiness hypothesis. -/
example (G : SimpleGraph Empty) [DecidableRel G.Adj] (w : Sym2 Empty → ℝ) :
    (laplacian (fun d : G.Dart => d.fst) (fun d => d.snd) (fun d => w d.edge / 2)).rank = 0 ∧
      Nat.card (G.deleteEdges {e | w e ≤ 0}).ConnectedComponent = 0 := by
  have h := rank_laplacian_dart_add_card_connectedComponent G (w := w)
    (fun e _ => Sym2.inductionOn e fun a _ => a.elim)
  rw [Fintype.card_eq_zero] at h
  omega

/-- (e) `P₃` with both weights `0`: `G_+` is edgeless with three components, rank `0`. -/
example : Nat.card ((pathGraph 3).deleteEdges
      {e | (0 : Sym2 (Fin 3) → ℝ) e ≤ 0}).ConnectedComponent = 3 ∧
    (laplacian (fun d : (pathGraph 3).Dart => d.fst) (fun d => d.snd)
      (fun d => (0 : Sym2 (Fin 3) → ℝ) d.edge / 2)).rank = 0 := by
  have hbot : (pathGraph 3).deleteEdges {e | (0 : Sym2 (Fin 3) → ℝ) e ≤ 0} = ⊥ := by
    ext u v
    simp
  have hc : Nat.card ((pathGraph 3).deleteEdges
      {e | (0 : Sym2 (Fin 3) → ℝ) e ≤ 0}).ConnectedComponent = 3 := by
    rw [hbot, natCard_connectedComponent_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h := rank_laplacian_dart_add_card_connectedComponent (pathGraph 3) (w := 0)
    (fun _ _ => le_rfl)
  rw [hc, Fintype.card_fin] at h
  exact ⟨hc, by omega⟩

/-- (g) One edge of weight `-1`: the quadratic form at `(1, -1)` is `-4`, so the
nonnegativity hypothesis of positive semidefiniteness cannot be dropped. -/
example : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (laplacian (fun d : (⊤ : SimpleGraph (Fin 2)).Dart => d.fst)
    (fun d => d.snd) (fun d => (fun _ => (-1 : ℝ)) d.edge / 2) *ᵥ ![1, -1]) = -4 := by
  rw [laplacian_dart_eq_diagonal_sub (⊤ : SimpleGraph (Fin 2)) (fun _ => (-1 : ℝ))]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]
  norm_num

/-- (f) `P₄` with weights `1, 0, 2`: `G` is connected but `G_+` has two components, so the
rank is `2`. -/
example : Nat.card ((pathGraph 4).deleteEdges {e | (fun e : Sym2 (Fin 4) =>
      if e = s(1, 2) then (0 : ℝ) else if e = s(2, 3) then 2 else 1) e ≤ 0}).ConnectedComponent =
        2 ∧
    (laplacian (fun d : (pathGraph 4).Dart => d.fst) (fun d => d.snd)
      (fun d => (fun e : Sym2 (Fin 4) =>
        if e = s(1, 2) then (0 : ℝ) else if e = s(2, 3) then 2 else 1) d.edge / 2)).rank = 2 := by
  set w : Sym2 (Fin 4) → ℝ := fun e => if e = s(1, 2) then (0 : ℝ) else if e = s(2, 3) then 2 else 1
    with hw
  set H := (pathGraph 4).deleteEdges {e | w e ≤ 0} with hH
  have hadj : ∀ u v : Fin 4, H.Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∧ ¬ (s(u, v) = s(1, 2)) := by
    intro u v
    simp only [hH, deleteEdges_adj, pathGraph_adj, Set.mem_ofPred_eq, hw]
    fin_cases u <;> fin_cases v <;> simp
  have hside : ∀ u v : Fin 4, H.Reachable u v → (u.val < 2 ↔ v.val < 2) := by
    intro u v ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | @cons a b c ha _ ih =>
      refine Iff.trans ?_ ih
      rw [hadj] at ha
      revert ha
      fin_cases a <;> fin_cases b <;> simp
  have h01 : H.Reachable 0 1 := ((hadj 0 1).2 (by decide)).reachable
  have h23 : H.Reachable 2 3 := ((hadj 2 3).2 (by decide)).reachable
  have hc : Nat.card H.ConnectedComponent = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨H.connectedComponentMk 0, H.connectedComponentMk 2, fun h => ?_, ?_⟩
    · have := hside 0 2 (ConnectedComponent.exact h)
      simp at this
    · ext c
      induction c using ConnectedComponent.ind with
      | h v =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true,
          ConnectedComponent.eq]
        fin_cases v
        · exact Or.inl (Reachable.refl _)
        · exact Or.inl h01.symm
        · exact Or.inr (Reachable.refl _)
        · exact Or.inr h23.symm
  have hnn : ∀ e ∈ (pathGraph 4).edgeSet, 0 ≤ w e := fun e _ => by
    rw [hw]; dsimp only; split_ifs <;> norm_num
  have h := rank_laplacian_dart_add_card_connectedComponent (pathGraph 4) (w := w) hnn
  rw [← hH, hc, Fintype.card_fin] at h
  exact ⟨hc, by omega⟩

end EndpointMapMultigraphWeightedDartLaplacianTest
