/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.ReplicaGraph
import CSLibExt.Complexity.NPComplete.LeafPowerRecognition.RootConstruction
import Mathlib.Data.Nat.Dist

/-! # Realizing the replica graph by a threshold on terminal distances -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction

private def slotOf (A v : ℕ) : Occ := ((v - A) / 4, (v - A) % 4)

private theorem slot_number {ts : List Quartet} {x : Occ} (hx : x ∈ occurrences ts) (A : ℕ) :
    slotOf A (number A x) = x := by
  have := mem_occ.mp hx
  apply Prod.ext <;> dsimp [slotOf, number] <;> omega

private theorem feasible_of_arms {A D F : ℕ} {ts : List Quartet}
    (hv : ∀ t ∈ ts, Valid A t) (hD : 0 < D) (hF : 0 < F)
    (p : ℕ → ℕ) (hp : ∀ i, p i ≤ D) (hz : ∃ i < A, p i = 0) (he : ∃ i < A, p i = D)
    (w : Occ → ℕ) (hw : ∀ x ∈ occurrences ts, 2 * F < w x ∧ w x ≤ 4 * F)
    (hl : ∀ x ∈ occurrences ts, ∀ y ∈ occurrences ts, number A x < number A y →
      tag ts x ≠ tag ts y → (link ts x y = true ↔
        w x + w y + 2 * F + Nat.dist (p (tag ts x)) (p (tag ts y)) ≤ 8 * F)) :
    LeafPowerRecognitionFeasible (replicaGraph A ts) := by
  let V := Fin (replicaGraph A ts).1
  let pos : Fin A → Fin (D + 1) := fun i => ⟨p i.val, Nat.lt_succ_of_le (hp _)⟩
  let owner (v : V) := if v.val < A then v.val else tag ts (slotOf A v.val)
  let arm (v : V) := if v.val < A then 4 * F else w (slotOf A v.val)
  have anc (i : Fin A) : owner (anchor ts i) = i.val ∧ arm (anchor ts i) = 4 * F := by
    simp [owner, arm, anchor, i.isLt]
  have occ (x : Occ) (hx : x ∈ occurrences ts) :
      owner (vertex A x hx) = tag ts x ∧ arm (vertex A x hx) = w x := by
    have h : ¬ number A x < A := by unfold number; omega
    simp [owner, arm, vertex, h, slot_number hx]
  have howner (v : V) : owner v < A ∧ 0 < arm v := by
    rcases vertex_cases v with ⟨i, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [(anc i).1, (anc i).2]
      exact ⟨i.isLt, by omega⟩
    · rw [(occ x hx).1, (occ x hx).2]
      exact ⟨tag_lt hv hx, (hw x hx).1.bot_lt⟩
  let center (v : V) : Fin A := ⟨owner v, (howner v).1⟩
  obtain ⟨z, hz, hz'⟩ := hz
  obtain ⟨e, he, he'⟩ := he
  refine feasible_of_spine (θ := 8 * F) pos center arm hD hF ⟨⟨z, hz⟩, hz'⟩
    ⟨⟨e, he⟩, he'⟩ (fun i => ⟨anchor ts i, Fin.ext (anc i).1⟩) (fun v => (howner v).2) ?_
  have ordered (i j : V) (h : i.val < j.val) :
      (Graph (replicaGraph A ts)).Adj i j ↔ arm i + arm j +
        (if owner i = owner j then 0 else
          2 * F + Nat.dist (p (owner i)) (p (owner j))) ≤ 8 * F := by
    rcases vertex_cases i with ⟨i, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases vertex_cases j with ⟨j, rfl⟩ | ⟨y, hy, rfl⟩
    · have hij : i.val ≠ j.val := ne_of_lt h
      rw [(anc i).1, (anc i).2, (anc j).1, (anc j).2, ite_eq_right hij]
      exact iff_of_false (not_adj_anchor i j) (by omega)
    · rw [adj_anchor hv i hy, (anc i).1, (anc i).2, (occ y hy).1, (occ y hy).2]
      have := hw y hy
      split <;> omega
    · dsimp [vertex, anchor, number] at h
      omega
    · rw [adj_vertex hv hx hy h, (occ x hx).1, (occ x hx).2, (occ y hy).1, (occ y hy).2]
      split
      · rename_i heq
        exact iff_of_true (by simp [link, heq]) (by have := hw x hx; have := hw y hy; omega)
      · rename_i hne
        rw [hl x hx y hy h hne]
        omega
  intro i j hij
  simp only [center, pos, Fin.mk.injEq]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · rw [ordered i j h]
    simp only [Nat.dist, Nat.add_assoc]
  · rw [SimpleGraph.adj_comm, ordered j i h]
    unfold Nat.dist
    split_ifs <;> omega

private theorem split_tests {qs : List Quartet} {p : ℕ → ℕ}
    (h : ∀ q ∈ qs, ∃ k, SplitAt p k q) (t : Quartet) (ht : t ∈ tests qs) :
    ∃ k, SplitAt (fun a => p (a / 3)) k t := by
  simp only [tests, List.mem_flatMap, List.mem_map, List.mem_range] at ht
  obtain ⟨q, hq, a, ha, b, hb, c, hc, d, hd, rfl⟩ := ht
  obtain ⟨k, hk⟩ := h q hq
  have div (i r : ℕ) (hr : r < 3) : replica i r / 3 = i := by unfold replica; omega
  exact ⟨k, by simpa only [SplitAt, div _ _ ha, div _ _ hb, div _ _ hc, div _ _ hd] using hk⟩

private theorem side_of_cut {ts : List Quartet} {i k : ℕ} {p : ℕ → ℕ}
    (h : SplitAt p k (ts.getD i (0, 0, 0, 0))) :
    (∀ j, (j < 2 → p (tag ts (i, j)) < k) ∧ (2 ≤ j → k < p (tag ts (i, j)))) ∨
    (∀ j, (j < 2 → k < p (tag ts (i, j))) ∧ (2 ≤ j → p (tag ts (i, j)) < k)) := by
  rcases h with h | h
  · left
    intro j
    dsimp [tag]
    split_ifs <;> omega
  · right
    intro j
    dsimp [tag]
    split_ifs <;> omega

private def armLength (F δ : ℕ) (d : Occ → ℕ) (x : Occ) :=
  (if short x then 3 * F - (x.1 + 1) * δ else 3 * F + (x.1 + 1) * δ) + 1 - d x

private theorem threshold {A F D δ : ℕ} {ts : List Quartet} {d : Occ → ℕ} {x y : Occ}
    (hδ : 2 * D + 2 < δ) (hx : 0 < d x ∧ d x ≤ D) (hy : 0 < d y ∧ d y ≤ D)
    (bx : (x.1 + 1) * δ + δ ≤ F) (by' : (y.1 + 1) * δ + δ ≤ F)
    (hslot : x.2 < 4 ∧ y.2 < 4) (hlt : number A x < number A y)
    (hne : tag ts x ≠ tag ts y) (r : ℕ) (hr : r ≤ D)
    (hs : x.1 = y.1 → (2 + r ≤ d x + d y ↔ (x.2 < 2 ↔ y.2 < 2))) :
    link ts x y = true ↔ armLength F δ d x + armLength F δ d y + 2 * F + r ≤ 8 * F := by
  have h₁ := Nat.mul_le_mul_right δ (show 1 ≤ x.1 + 1 by omega)
  rw [one_mul] at h₁
  unfold number at hlt
  have le (x : Occ) (hx : d x ≤ D) (hb : (x.1 + 1) * δ + δ ≤ F) :
      armLength F δ d x + d x + (if short x then (x.1 + 1) * δ else 0) =
        3 * F + 1 + (if short x then 0 else (x.1 + 1) * δ) := by
    unfold armLength
    split <;> omega
  have ex := le x hx.2 bx
  have ey := le y hy.2 by'
  by_cases h : x.1 = y.1
  · specialize hs h
    have ho : (x.1 + 1) * δ = (y.1 + 1) * δ := by rw [h]
    simp only [link, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      short, hne, h, lt_self_iff_false] at ex ey ⊢
    split_ifs at ex ey <;> simp_all only [false_or, true_and, false_and, or_false,
      true_or, and_true, and_false, true_iff, false_iff] <;> omega
  · have hlt' : x.1 < y.1 := by omega
    have ho := Nat.mul_le_mul_right δ (show x.1 + 1 + 1 ≤ y.1 + 1 by omega)
    rw [Nat.succ_mul] at ho
    cases sx : short x <;> cases sy : short y <;>
      simp [link, hne, hlt', h, sx, sy] at ex ey ⊢ <;> omega

/-- A layout of valid quartets on `a ≥ 2` species gives a leaf root for the replica graph
with `3 * a` anchors and all tests in `tests qs`. -/
theorem feasible_of_layout {a : ℕ} {qs : List Quartet} (ha : 2 ≤ a)
    (hv : ∀ q ∈ qs, Valid a q) (hl : Layout qs) :
    LeafPowerRecognitionFeasible (replicaGraph (3 * a) (tests qs)) := by
  obtain ⟨D, q, hD, h₀, h₁, hq, hsplit⟩ := hl
  let p := fun i : ℕ => q (i / 3)
  let ts := tests qs
  have cuts (i : ℕ) : ∃ k, i < ts.length → SplitAt p k (ts.getD i (0, 0, 0, 0)) := by
    by_cases hi : i < ts.length
    · obtain ⟨k, hk⟩ := split_tests hsplit _ (show ts[i] ∈ tests qs from List.getElem_mem hi)
      exact ⟨k, fun _ => by rw [List.getD_eq_getElem _ _ hi]; exact hk⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose k hk using cuts
  let d (x : Occ) := Nat.dist (p (tag ts x)) (k x.1)
  let δ := 4 * (D + 1)
  let F := (ts.length + 2) * δ
  have hδ : 2 * D + 2 < δ := by unfold δ; omega
  have hp (i : ℕ) : p i ≤ D := hq _
  have hd (x : Occ) (hx : x ∈ occurrences ts) : 0 < d x ∧ d x ≤ D := by
    obtain ⟨i, j⟩ := x
    have hs := hk i (mem_occ.mp hx).1
    have hle : k i ≤ D := by
      rcases hs with ⟨_, _, h, _⟩ | ⟨h, _⟩ <;> exact h.le.trans (hp _)
    have := hp (tag ts (i, j))
    dsimp only [d, Nat.dist]
    rcases side_of_cut hs with h | h <;> specialize h j <;> omega
  have bound (x : Occ) (hx : x ∈ occurrences ts) : (x.1 + 1) * δ + δ ≤ F := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right δ (by have := mem_occ.mp hx; omega)
  have hF : 0 < F := Nat.mul_pos (by omega) (by omega)
  refine feasible_of_arms (tests_valid hv) hD hF p hp ⟨0, by omega, h₀⟩
    ⟨3, by omega, h₁⟩ (armLength F δ d) ?_ ?_
  · intro x hx
    have := hd x hx
    have := bound x hx
    unfold armLength
    split <;> omega
  · intro x hx y hy hlt hne
    refine threshold hδ (hd x hx) (hd y hy) (bound x hx) (bound y hy)
      ⟨(mem_occ.mp hx).2, (mem_occ.mp hy).2⟩ hlt hne _ ?_ ?_
    · have := hp (tag (tests qs) x)
      have := hp (tag (tests qs) y)
      unfold Nat.dist
      omega
    · intro heq
      rcases x with ⟨i, j⟩
      rcases y with ⟨i', j'⟩
      change i = i' at heq
      subst i'
      have hs := hk i (mem_occ.mp hx).1
      dsimp only [d, Nat.dist, ts] at *
      rcases side_of_cut hs with h | h <;> have := h j <;> have := h j' <;> omega

end MetaMathlibExt.Complexity.NPComplete.LeafPowerRecognition.Reduction
