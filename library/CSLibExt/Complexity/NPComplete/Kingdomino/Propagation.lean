/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Signals
import Mathlib.Tactic.ByContra

/-!
# A signal needs room to propagate

If all later colors are fresh and the tower is closed, reaching the end of an output chain
requires a new site at each step. This rules out propagation from a trapped output.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

open Reduction Selector

variable {B C D : List PlacedCell} {τ : List Domino} {k i n : ℕ}

/-- A route within `P` is also a route within any superset `Q`. This is a corollary of
Mathlib's `Relation.ReflTransGen.mono` applied to the allowed endpoints of each step. -/
theorem Selector.Route.enlarge {P Q : ℤ × ℤ → Prop} {x y : ℤ × ℤ}
    (r : Route P x y) (h : ∀ z, P z → Q z) : Route Q x y := by
  unfold Route at r ⊢
  refine Relation.ReflTransGen.mono ?_ _ _ r
  exact fun _ _ e => ⟨h _ e.1, h _ e.2.1, e.2.2⟩

/-- On a board with no repeated positions a site cannot carry two colors. This is a corollary
of Mathlib's `List.nodup_map_iff_inj_on` for the projection to positions. -/
theorem Occupied.unique {u} {x y : ℕ} (h : Occupied B x u) (g : Occupied B y u)
    (hn : (B.map Prod.fst).Nodup) : x = y := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := g
  have nd : B.Nodup := hn.of_map _
  have e := (List.nodup_map_iff_inj_on nd).mp hn _ ha _ hb rfl
  exact (Prod.mk.inj (Prod.mk.inj e).2).1

/-- If `Joined B` holds, `B` has a cell of color `x` with one crown at `u`, and color `x`
occupies `v`, then there is a route from `u` to `v` through sites of color `x`. -/
theorem Joined.route (h : Joined B) {u v : ℤ × ℤ} {x : ℕ}
    (hu : (u, x, 1) ∈ B) (hv : Occupied B x v) : Route (Occupied B x) u v := by
  obtain ⟨n, hn⟩ := hv
  exact h _ hu one_ne_zero _ hn rfl

/-- For each cell in the inventory of `chain i k`, there exists a stage `h ≤ 401` such that its
color is `wire i k h`. -/
theorem chain_colors {c} (hc : c ∈ stock (chain i k)) :
    ∃ h ≤ 401, c.1 = wire i k h := by
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
  have hj' := List.mem_range.mp hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨j, by omega, rfl⟩
  · exact ⟨j + 1, by omega, rfl⟩

/-- The `n` successive links pairing wire stages `h` and `h + 1` for `0 ≤ h < n`. -/
def links (i k n : ℕ) := (List.range n).map fun h => tile (wire i k h) (wire i k (h + 1))

private theorem trace {P : ℤ × ℤ → Prop} {z : ℤ × ℤ} (h : Sealed B)
    (pre : ∀ j, 0 < j → j ≤ n → Absent B (wire i k j))
    (seed : ∀ u, Occupied B (wire i k 0) u → Route P z u ∧ P u)
    (p : Plays B (links i k n) C) (sub : C ⊆ D)
    (allowed : ∀ j, j ≤ n → ∀ u, Occupied D (wire i k j) u → P u)
    (live : ¬Absent C (wire i k n)) :
    (∀ u, Occupied C (wire i k n) u → Route P z u) ∧
    ∀ j, j ≤ n → ∃ u, Occupied C (wire i k j) u ∧ Route P z u := by
  induction n generalizing C with
  | zero =>
    change Plays B [] C at p
    cases p
    refine ⟨fun u hu => (seed u hu).1, ?_⟩
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    unfold Absent at live
    push Not at live
    obtain ⟨⟨u, x, a⟩, hu, hx⟩ := live
    change x = _ at hx
    subst x
    exact ⟨u, ⟨a, hu⟩, (seed _ ⟨a, hu⟩).1⟩
  | succ n ih =>
    rw [links, List.range_succ, List.map_append, List.map_singleton] at p
    obtain ⟨M, l, r⟩ := plays_append.mp p
    obtain ⟨N, m, q⟩ := r.split
    cases q
    have absent : Absent M (wire i k (n + 1)) := by
      intro c hc
      rcases l.source hc with old | new
      · exact pre _ (by omega) le_rfl c old
      obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp new
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      have hj' := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      change c.2.1 ≠ _
      rcases he with e | e <;> rw [e] <;> simp only [tile, wire] <;> omega
    have shut := h.mono l.subset
    have hl : ¬Absent M (wire i k n) := by
      intro miss
      exact live ((m.idle shut miss absent).symm ▸ absent)
    have hsub := m.subset
    have prev := ih (fun j hj hj' => pre j hj (by omega)) l (List.Subset.trans hsub sub)
      (fun j hj => allowed j (by omega)) hl
    have last : ∀ w, Occupied C (wire i k (n + 1)) w → Route P z w := by
      intro w hw
      cases m with
      | lose => exact (live absent).elim
      | @put u v hp =>
        obtain ⟨a, hw⟩ := hw
        have we : w = v := by
          rcases List.mem_append.mp hw with hm | hm
          · exact (absent _ hm rfl).elim
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, tile] at hm
          rcases hm with hm | hm
          · have := hm.2.1; unfold wire at this; omega
          · exact hm.1
        subst w
        have pu := allowed n (by omega) u ⟨_, sub (List.mem_append_right _ (.head _))⟩
        have pv := allowed (n + 1) le_rfl v ⟨_, sub hw⟩
        obtain ⟨hadj, _, _, hf, ht⟩ := hp
        rcases ht with (hu | ⟨c, hc, ha, he⟩) | (hv | ⟨c, hc, _, he⟩)
        · obtain ⟨c, hc, he⟩ := shut u hu
          exact ((hf c hc).1 he).elim
        · change c.2.1 = wire i k n at he
          have co : (c.1, wire i k n, c.2.2) ∈ M := by rw [← he]; exact hc
          exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (prev.1 _ ⟨_, co⟩)
            ⟨allowed n (by omega) _ ⟨_, sub (hsub co)⟩, pu, ha.symm⟩) ⟨pu, pv, hadj⟩
        · obtain ⟨c, hc, he⟩ := shut v hv
          exact ((hf c hc).2 he).elim
        · exact (absent c hc he).elim
    refine ⟨last, ?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · unfold Absent at live
      push Not at live
      obtain ⟨⟨u, x, a⟩, hu, hx⟩ := live
      change x = _ at hx
      subst x
      exact ⟨u, ⟨a, hu⟩, last _ ⟨a, hu⟩⟩
    · obtain ⟨u, ⟨a, ha⟩, r⟩ := prev.2 j (by omega)
      exact ⟨u, ⟨a, hsub ha⟩, r⟩

/-- **No signal in a small pocket.** Play the chain of port `k` of selector `i` from a sealed
board `B` with stages 1 through 401 absent. Suppose every stage-zero cell in `B` lies in `P`
and has a route from `z` within `P`. The resulting board `C` is contained in a board `D` with
distinct positions, where all cells of this wire at stages 0 through 401 lie in `P`. If every
route from `z` within `P` ends in the coordinate box of a set `S` of at most twenty sites,
then the terminal color is absent from `C`. -/
theorem trapped_absent {P : ℤ × ℤ → Prop} {z : ℤ × ℤ} {S : Finset (ℤ × ℤ)}
    (h : Sealed B) (pre : ∀ j, 0 < j → j ≤ 401 → Absent B (wire i k j))
    (seed : ∀ u, Occupied B (wire i k 0) u → Route P z u ∧ P u)
    (p : Plays B (chain i k) C) (sub : C ⊆ D) (hn : (D.map Prod.fst).Nodup)
    (allowed : ∀ j, j ≤ 401 → ∀ u, Occupied D (wire i k j) u → P u)
    (trap : ∀ u, Route P z u → u ∈ box S) (size : S.card ≤ 20) :
    Absent C (wire i k 401) := by
  classical
  by_contra live
  have hh := (trace h pre seed p sub allowed live).2
  have hs (j : Fin 402) : ∃ u, Occupied D (wire i k j) u ∧ u ∈ box S := by
    obtain ⟨u, ⟨a, ha⟩, r⟩ := hh j (by omega)
    exact ⟨u, ⟨a, sub ha⟩, trap _ r⟩
  let f (j : Fin 402) := (hs j).choose
  have inj : Function.Injective f := by
    intro x y e
    have hx : Occupied D (wire i k x) (f x) := (hs x).choose_spec.1
    rw [e] at hx
    have eq := hx.unique (hs y).choose_spec.1 hn
    unfold wire at eq
    omega
  have hle := Finset.card_le_card_of_injOn (s := Finset.univ) (t := box S) f
    (fun j _ => (hs j).choose_spec.2) inj.injOn
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have := box_card size
  omega

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
