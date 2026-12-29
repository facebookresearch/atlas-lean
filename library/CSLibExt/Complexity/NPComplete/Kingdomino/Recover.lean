/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Obstruction
import Mathlib.Tactic.FinCases

/-!
# Recovering contacts from an arbitrary play

Only the vertex block introduces its hub and bridge colors. Their diagram can therefore be
read from that part of the play, even though connectedness is asserted on the final board.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

open Selector

variable {B C D : List PlacedCell} {x y i k : ℕ} {τ : List Domino}

/-- The interval reserved for one selector and its signals. -/
def Zone (i x : ℕ) := 10000 * i + 11 ≤ x ∧ x < 10000 * i + 3000

/-- Interval reserved for the protected colors of the selector. -/
def Hub (i x : ℕ) := 10000 * i + 11 ≤ x ∧ x < 10000 * i + 20

/-- For `k < 3` and `h ≤ 401`, the color `wire i k h` belongs to `Zone i` but not `Hub i`. -/
theorem wire_zone {h : ℕ} (hk : k < 3) (hh : h ≤ 401) :
    Zone i (wire i k h) ∧ ¬Hub i (wire i k h) := by
  unfold Zone wire Hub
  omega

/-- For a play of `τ` from `B` to `C`, there exists a list `l` of added cells such that
`C = B ++ l` and their color and crown pairs form a sublist of `stock τ`. -/
theorem additions (p : Plays B τ C) :
    ∃ l, C = B ++ l ∧ (l.map Prod.snd).Sublist (stock τ) := by
  induction p with
  | nil => exact ⟨[], by simp, .slnil⟩
  | @cons B C D d τ m p ih =>
    obtain ⟨l, rfl, h⟩ := ih
    cases m with
    | put hp =>
      rw [List.append_assoc]
      exact ⟨_, rfl, .cons_cons _ (.cons_cons _ h)⟩
    | lose => exact ⟨l, rfl, .cons _ (.cons _ h)⟩

private theorem mandatory (p : Plays B τ C) (h : tile x y ∈ τ) (hx : x % 2 = 1) :
    ∃ u v, (u, x, 1) ∈ C ∧ Occupied C y v ∧ boardGraph.Adj v u := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp h
  obtain ⟨M, _, q⟩ := plays_append.mp p
  obtain ⟨N, m, t⟩ := q.split
  obtain ⟨u, v, e, rfl⟩ := m.required hx
  exact ⟨u, v, t.subset (List.mem_append_right _ (by simp [hx])),
    ⟨_, t.subset (List.mem_append_right _ (.tail _ (.head _)))⟩, e.1.symm⟩

private def base (i : ℕ) :=
  [tile 0 (lower i), tile 0 (lower i), tile 0 (lower i), tile (lower i) (lower i),
    tile (lower i) (bar i 0), tile (lower i) (bar i 1), tile (lower i) (bar i 2),
    tile (bar i 0) (wire i 0 0), tile (bar i 1) (wire i 1 0), tile (bar i 2) (wire i 2 0)]

private theorem sites (p : Plays B (core i) C) (prior : ∀ x, Zone i x → Absent B x)
    (after : ∀ c ∈ D, Hub i c.2.1 → c ∈ C) :
    ∃ S : Finset (ℤ × ℤ), S.card ≤ 20 ∧ ∀ u x, Hub i x → Occupied D x u → u ∈ S := by
  classical
  obtain ⟨l, rfl, hl⟩ := additions p
  let f (c : ℕ × ℕ) := decide (10000 * i + 11 ≤ c.1 ∧ c.1 < 10000 * i + 20)
  let t := l.filter fun c => f c.2
  have len : ((stock (core i)).filter f).length = 20 := by
    simp only [core, stock, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.filter_cons, tile, f, decide_eq_true_eq]
    simp [lower, upper, bar, wire, Nat.add_assoc]
  have le : t.length ≤ 20 := by
    rw [← len]
    simpa [t, List.filter_map, Function.comp_def] using (hl.filter f).length_le
  refine ⟨(t.map Prod.fst).toFinset,
    (List.toFinset_card_le _).trans (by rwa [List.length_map]), ?_⟩
  rintro u x hx ⟨a, ha⟩
  have hc := after _ ha hx
  rcases List.mem_append.mp hc with old | new
  · exact (prior x ⟨hx.1, by have := hx.2; omega⟩ _ old rfl).elim
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u, x, a),
    List.mem_filter.mpr ⟨new, decide_eq_true hx⟩, rfl⟩)

private theorem upper_absent (p : Plays B (base i) C) (prior : ∀ x, Zone i x → Absent B x) :
    Absent C (upper i) := by
  intro c hc
  rcases p.source hc with old | new
  · exact prior _ (by unfold Zone upper; omega) _ old
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp new
  simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hd h
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h with h | h <;> rw [h] <;> simp only [tile, upper, lower, bar, wire] <;> omega

private theorem top_move (m : Move B (tile (upper i) (bar i k)) C) :
    ∃ u v, boardGraph.Adj u v ∧ (∀ c ∈ B, c.1 ≠ u) ∧
      C = B ++ [(u, upper i, 1), (v, bar i k, 1)] := by
  have odd : upper i % 2 = 1 := by unfold upper; omega
  obtain ⟨u, v, h, rfl⟩ := m.required odd
  refine ⟨u, v, h.1, fun c hc => (h.2.2.2.1 _ hc).1, ?_⟩
  rw [odd, show bar i k % 2 = 1 by unfold bar; omega]

/-- **Realized contacts.** Suppose a play of `core i` from `B` to `C` starts with every color in
`Zone i` absent. If `C ⊆ D` and every cell of `D` whose color is in `Hub i` belongs to `C`, then
there exists a selector skeleton for `i` on `D`. -/
theorem skeleton_of_play (p : Plays B (core i) C) (prior : ∀ x, Zone i x → Absent B x)
    (sub : C ⊆ D) (after : ∀ c ∈ D, Hub i c.2.1 → c ∈ C) : Nonempty (Skeleton D i) := by
  obtain ⟨S, hS, cover⟩ := sites p prior after
  have lower_contact (k : Fin 3) : ∃ x y, (x, lower i, 1) ∈ D ∧ Occupied D (bar i k) y ∧
      boardGraph.Adj y x := by
    have ht : tile (lower i) (bar i k) ∈ core i := by fin_cases k <;> simp [core]
    obtain ⟨x, y, hx, ⟨a, hy⟩, e⟩ := mandatory p ht (by unfold lower; omega)
    exact ⟨x, y, sub hx, ⟨a, sub hy⟩, e⟩
  change Plays B (base i ++ [tile (upper i) (bar i 0), tile (upper i) (bar i 1),
    tile (upper i) (bar i 2)]) C at p
  obtain ⟨M, q, p⟩ := plays_append.mp p
  have no := upper_absent q prior
  obtain ⟨M₁, a, p⟩ := p.split
  obtain ⟨M₂, b, p⟩ := p.split
  obtain ⟨M₃, c, p⟩ := p.split
  cases p
  obtain ⟨u, x, hu, _, rfl⟩ := top_move a
  obtain ⟨v, y, hv, fresh, rfl⟩ := top_move b
  obtain ⟨w, z, hw, last, rfl⟩ := top_move c
  have huv : u ≠ v := fresh _ (List.mem_append_right _ (.head _))
  have huw : u ≠ w := last _ (List.mem_append_left _ (List.mem_append_right _ (.head _)))
  have hvw : v ≠ w := last _ (List.mem_append_right _ (.head _))
  let t : Fin 3 → ℤ × ℤ := fun k => if k = 0 then u else if k = 1 then v else w
  let r : Fin 3 → ℤ × ℤ := fun k => if k = 0 then x else if k = 1 then y else z
  refine ⟨⟨S, hS, ?_, t, ?_, ?_, ?_, r, ?_, ?_, lower_contact⟩⟩
  · rintro a (h | h | ⟨k, h⟩)
    · exact cover _ _ (by unfold Hub lower; omega) h
    · exact cover _ _ (by unfold Hub upper; omega) h
    · exact cover _ _ (by unfold Hub bar; omega) h
  · intro k l
    fin_cases k <;> fin_cases l <;> simp [t, huv, huw, hvw, Ne.symm huv, Ne.symm huw, Ne.symm hvw]
  · rintro a ⟨n, ha⟩
    have h := after _ ha (show Hub i (upper i) by unfold Hub upper; omega)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    have hn : (a, upper i, n) ∉ M := fun e => no _ e rfl
    have hb (k) : upper i ≠ bar i k := by unfold upper bar; omega
    simp only [hn, hb, false_and, and_false, or_false, false_or] at h
    rcases h with (⟨e, _⟩ | ⟨e, _⟩) | ⟨e, _⟩
    · exact ⟨0, e⟩
    · exact ⟨1, e⟩
    · exact ⟨2, e⟩
  · intro k; apply sub; fin_cases k <;> simp [t]
  · intro k; apply sub; fin_cases k <;> simp [r]
  · intro k; fin_cases k
    · exact hu
    · exact hv
    · exact hw

private theorem mate (p : Plays B τ C)
    (init : ∀ u, Occupied B y u → ∃ v, Occupied B x v ∧ boardGraph.Adj v u)
    (unique : ∀ d ∈ τ, d.1.1 ≠ y ∧ (d.2.1 = y → d.1.1 = x)) :
    ∀ u, Occupied C y u → ∃ v, Occupied C x v ∧ boardGraph.Adj v u := by
  induction p with
  | nil => exact init
  | @cons B M C d τ m p ih =>
    obtain ⟨⟨h₁, h₂⟩, ht⟩ := List.forall_mem_cons.mp unique
    refine ih ?_ ht
    cases m with
    | lose => exact init
    | @put v w h =>
      rintro u ⟨a, ha⟩
      rcases List.mem_append.mp ha with old | new
      · obtain ⟨z, ⟨b, hb⟩, e⟩ := init u ⟨a, old⟩
        exact ⟨z, ⟨b, List.mem_append_left _ hb⟩, e⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at new
      rcases new with ⟨_, e⟩ | ⟨rfl, e⟩
      · exact (h₁ (congrArg Prod.fst e.symm)).elim
      · refine ⟨v, ⟨d.1.2, ?_⟩, h.1⟩
        rw [← h₂ (congrArg Prod.fst e.symm)]
        exact List.mem_append_right _ (.head _)

/-- If a play of `core i` from `B` to `C` starts with every color in `Zone i` absent and
`k < 3`, then each site of color `wire i k 0` in `C` has a neighbor of color `bar i k` in `C`. -/
theorem seed_mate (p : Plays B (core i) C) (prior : ∀ x, Zone i x → Absent B x) (hk : k < 3) :
    ∀ u, Occupied C (wire i k 0) u → ∃ v, Occupied C (bar i k) v ∧ boardGraph.Adj v u := by
  refine mate p ?_ ?_
  · rintro u ⟨a, ha⟩
    exact (prior _ (wire_zone hk (Nat.zero_le _)).1 _ ha rfl).elim
  · simp only [core, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, tile,
      lower, upper, bar, wire, and_true]
    repeat' apply And.intro
    all_goals omega

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
