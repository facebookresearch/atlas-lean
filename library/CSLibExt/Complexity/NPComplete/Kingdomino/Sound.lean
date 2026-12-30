/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Palette
import Mathlib.Tactic.FinCases

/-!
# Soundness of the KINGDOMINO reduction

Cut any successful play at a chosen vertex, recover the selector on the final board, and
apply the finite obstruction to its three output chains. One terminal is absent before the
edge tests, so the tests extract a proper coloring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

open Selector

variable {B C D E F : List PlacedCell} {i k n : ℕ}

private theorem other_chains {l : List ℕ} (p : Plays B (l.flatMap (chain i)) C)
    (hl : ∀ j ∈ l, j < 3 ∧ j ≠ k) {a : PlacedCell} (ha : a ∈ C)
    {h} (hh : h ≤ 401) (he : a.2.1 = wire i k h) : a ∈ B := by
  rcases p.source ha with h | h
  · exact h
  obtain ⟨j, hj, u, hu, e⟩ := chain_list_colors h
  have := hl j hj
  unfold wire at he e
  omega

private theorem trapped_output (corePlay : Plays B (core i) C) (prior : ∀ x, Zone i x → Absent B x)
    (lock : Sealed C) (chains : Plays C ([0, 1, 2].flatMap (chain i)) D)
    (sub : D ⊆ F) (hn : (F.map Prod.fst).Nodup) (hj : Joined F)
    (after : ∀ c ∈ F, Hub i c.2.1 → c ∈ C) : ∃ k : Fin 3, Absent D (wire i k 401) := by
  have cs := List.Subset.trans chains.subset sub
  obtain ⟨s⟩ := skeleton_of_play corePlay prior cs after
  obtain ⟨k, P, z, bridge, allowed, trap⟩ := s.pocket hn hj
  refine ⟨k, ?_⟩
  have split : ∃ l r : List ℕ, [0, 1, 2] = l ++ k.val :: r ∧
      (∀ j ∈ l, j < 3 ∧ j ≠ k.val) ∧ (∀ j ∈ r, j < 3 ∧ j ≠ k.val) := by
    fin_cases k
    · exact ⟨[], [1, 2], by decide⟩
    · exact ⟨[0], [2], by decide⟩
    · exact ⟨[0, 1], [], by decide⟩
  obtain ⟨l, r, e, hl, hr⟩ := split
  rw [e, List.flatMap_append, List.flatMap_cons] at chains
  obtain ⟨M, before, tail⟩ := plays_append.mp chains
  obtain ⟨N, ch, rest⟩ := plays_append.mp tail
  have pre (a : ℕ) (ha : 0 < a) (hb : a ≤ 401) : Absent M (wire i k a) := by
    intro t ht he
    have hc := other_chains before hl ht hb he
    rcases corePlay.source hc with old | new
    · exact prior _ (wire_zone k.isLt hb).1 t old he
    rcases core_colors new with h | h | ⟨j, hj, h⟩
    · unfold wire at he; omega
    · exact (wire_zone k.isLt hb).2 (he ▸ h)
    · unfold wire at he h; omega
  have seed (u) (h : Occupied M (wire i k 0) u) : Route P z u ∧ P u := by
    obtain ⟨a, ha⟩ := h
    have h' := other_chains before hl ha (Nat.zero_le 401) rfl
    obtain ⟨v, ⟨b, hv⟩, he⟩ := seed_mate corePlay prior k.isLt u ⟨a, h'⟩
    obtain ⟨r, hp⟩ := bridge v ⟨b, cs hv⟩
    have pu := allowed 0 (by decide) u ⟨a, cs h'⟩
    exact ⟨Relation.ReflTransGen.tail r ⟨hp, pu, he⟩, pu⟩
  have no := trapped_absent (lock.mono before.subset) pre seed ch
    (List.Subset.trans rest.subset sub) hn allowed trap s.bound
  exact fun t ht he => no t (other_chains rest hr ht le_rfl he) he

private theorem absent_block (prior : Prior B i) (lock : Sealed B) (play : Plays B (block i) C)
    (sub : C ⊆ F) (hn : (F.map Prod.fst).Nodup) (hj : Joined F)
    (after : ∀ c ∈ F, Hub i c.2.1 → c ∈ C) : ∃ k : Fin 3, Absent C (wire i k 401) := by
  rw [block] at play
  obtain ⟨M, left, tail⟩ := plays_append.mp play
  obtain ⟨N, rail, corePlay⟩ := plays_append.mp left
  have before (x) (h : Zone i x) : Absent N x := by
    intro c hc
    rcases rail.source hc with old | new
    · exact prior.free _ h _ old
    obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp new
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd
    have h0 : c.2.1 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with e | e <;> rw [e] <;> rfl
    unfold Zone at h
    omega
  have chains : Plays M ([0, 1, 2].flatMap (chain i)) C := by simpa using tail
  refine trapped_output corePlay before (lock.mono left.subset) chains sub hn hj ?_
  intro c hc hh
  rcases chains.source (after c hc hh) with old | new
  · exact old
  obtain ⟨k, hk, a, ha, e⟩ := chain_list_colors new
  have hk' : k < 3 := by simp at hk; omega
  exact ((wire_zone hk' ha).2 (e ▸ hh)).elim

private theorem absent_vertex {es : List (ℕ × ℕ)}
    (p : Plays [] (start ++ (List.range n).flatMap block) C)
    (tests : Plays C (es.zipIdx.flatMap checks) F) (hn : (F.map Prod.fst).Nodup)
    (hj : Joined F) (hi : i < n) : ∃ k : Fin 3, Absent C (wire i k 401) := by
  have e : List.range n = List.range i ++ i :: List.range' (i + 1) (n - i - 1) := by
    rw [List.range_eq_range', List.range_eq_range']
    have ht := List.range'_append (s := 0) (m := i) (n := n - i) (step := 1)
    rw [show n - i = (n - i - 1) + 1 by omega, List.range'_succ (s := 0 + 1 * i),
      show i + (n - i - 1 + 1) = n by omega, Nat.one_mul, Nat.zero_add] at ht
    exact ht.symm
  rw [e, List.flatMap_append, List.flatMap_cons, ← List.append_assoc] at p
  obtain ⟨B, before, p⟩ := plays_append.mp p
  obtain ⟨D, play, tail⟩ := plays_append.mp p
  have lock : Sealed B := by
    obtain ⟨_, p₀, q⟩ := plays_append.mp before
    exact (sealed_start p₀).mono q.subset
  have old (c) (hc : c ∈ C) (hz : Zone i c.2.1) : c ∈ D := by
    rcases tail.source hc with h | h
    · exact h
    obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨l, _, rfl⟩ := List.mem_range'.mp hj
    have h := block_colors (i := i + 1 + 1 * l) (c := c.2) (List.mem_flatMap.mpr ⟨d, hd, he⟩)
    unfold Zone at h hz
    omega
  obtain ⟨k, hk⟩ := absent_block (prior_blocks before) lock play
    (List.Subset.trans tail.subset tests.subset) hn hj (fun c hc hh =>
      old c (hub_before_tests tests i c hc hh) (by unfold Hub at hh; unfold Zone; omega))
  refine ⟨k, fun c hc he => hk c (old _ hc ?_) he⟩
  rw [he]
  exact (wire_zone k.isLt le_rfl).1

/-- **Soundness.** Suppose both endpoints of every edge in `es` are below `n`. If the
KINGDOMINO instance for `n` and `es` is feasible, there is a three-coloring assigning
distinct colors to the endpoints of every edge in `es`. -/
theorem coloring_of_feasible {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : KingdominoFeasible (instanceOf n es)) :
    ∃ f : ℕ → Fin 3, ∀ e ∈ es, f e.1 ≠ f e.2 := by
  classical
  obtain ⟨F, p, hj⟩ := (feasible_ceiling_iff (tagged_tape n es)).mp h
  have hn := p.nodup (by simp)
  obtain ⟨C, blocks, tests⟩ := plays_append.mp p
  have dead (i : ℕ) : ∃ k : Fin 3, i < n → Absent C (wire i k 401) := by
    by_cases hi : i < n
    · obtain ⟨k, h⟩ := absent_vertex blocks tests hn hj hi
      exact ⟨k, fun _ => h⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  let f (i) := (dead i).choose
  obtain ⟨A, p₀, q⟩ := plays_append.mp blocks
  exact ⟨f, separate f tests ((sealed_start p₀).mono q.subset) (prior_blocks blocks).fresh
    (fun e he => ⟨(dead _).choose_spec (hb e he).1, (dead _).choose_spec (hb e he).2⟩)⟩

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
