/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Tests
import Mathlib.Tactic.FinCases

/-!
# Laying the output chains

A buried seed has no free neighboring cell. Its first link must be lost, and so must each
following link. Each exposed seed, in contrast, has its own strip in which the chain can
be laid straight upward.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

variable {B C D : List PlacedCell} {i k l n : ℕ} {f : ℕ → Fin 3}

/-- For every site of color `x` on `B`, each neighboring site contains a cell of `B`. -/
def Buried (B : List PlacedCell) (x : ℕ) : Prop :=
  ∀ u, Occupied B x u → ∀ v, boardGraph.Adj v u → ∃ c ∈ B, c.1 = v

/-- The wire colors of selector `i`, port `k`, at stages 1 through 401 are absent from `B`.
The stage-zero color is buried if `k = f i` and ready in column `lane f i k` otherwise. -/
def Seed (B : List PlacedCell) (f : ℕ → Fin 3) (i k : ℕ) :=
  (∀ a, 0 < a → a ≤ 401 → Absent B (wire i k a)) ∧
  (k = (f i).val → Buried B (wire i k 0)) ∧
  (k ≠ (f i).val → Ready B (wire i k 0) (lane f i k))

/-- The stage-401 wire color of selector `i`, port `k`, is absent from `B` if `k = f i`
and ready in column `lane f i k` otherwise. -/
def Output (B : List PlacedCell) (f : ℕ → Fin 3) (i k : ℕ) :=
  (k = (f i).val → Absent B (wire i k 401)) ∧
  (k ≠ (f i).val → Ready B (wire i k 401) (lane f i k))

private theorem buried_lost {x y} (h : Sealed B) (hx : Buried B x) (hy : Absent B y)
    (ex : x % 2 = 0) (ey : y % 2 = 0) : Move B (tile x y) B := by
  refine .lose ?_ ex ey
  rintro u v ⟨_, _, _, hf, (h₁ | ⟨c, hc, ha, he⟩) | (h₂ | ⟨c, hc, _, he⟩)⟩
  · obtain ⟨c, hc, e⟩ := h _ h₁; exact (hf c hc).1 e
  · change c.2.1 = x at he
    obtain ⟨d, hd, e⟩ := hx c.1 ⟨c.2.2, by rw [← he]; exact hc⟩ u ha
    exact (hf d hd).1 e
  · obtain ⟨c, hc, e⟩ := h _ h₂; exact (hf c hc).2 e
  · exact hy c hc he

private theorem lost_chain (h : Sealed B) (hx : Buried B (wire i k 0))
    (hy : ∀ j, 0 < j → j ≤ n → Absent B (wire i k j)) : Plays B (links i k n) B := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [links, List.range_succ, List.map_append, List.map_singleton]
    have start : Buried B (wire i k n) := by
      by_cases he : n = 0
      · exact he.symm ▸ hx
      · exact fun u hu => ((hy n (by omega) (by omega)).not_occupied u hu).elim
    exact (ih (fun j hj h' => hy j hj (by omega))).thenPlay
      (.cons (buried_lost h start (hy _ (by omega) le_rfl) (by unfold wire; omega)
        (by unfold wire; omega)) .nil)

private theorem live_chain {a : ℤ} (h : Ready B (wire i k 0) a) (g : Fits B) (n : ℕ) :
    ∃ C, Plays B (links i k n) C ∧ Fits C ∧ Ready C (wire i k n) a ∧
      Adds B C (fun u => u.1 = a ∧ 0 < u.2) := by
  induction n with
  | zero => exact ⟨B, .nil, g, h, fun _ hc => .inl hc⟩
  | succ n ih =>
    obtain ⟨M, p, m, ready, add⟩ := ih
    obtain ⟨C, q, r, ext⟩ := ready.raise (wire i k (n + 1))
    rw [links, List.range_succ, List.map_append, List.map_singleton]
    exact ⟨C, p.thenPlay (.cons q .nil), m.silent q (by unfold wire; omega)
      (by unfold wire; omega), r, add.trans ext⟩

/-- Given `Seed B f i k`, `Fits B` and a sealed tower, there is a play of `chain i k` that
preserves `Fits` and establishes `Output` for this port. This play adds no cells if `k = f i`.
Otherwise its new cells lie at positive heights in column `lane f i k`. -/
theorem layChain (seed : Seed B f i k) (g : Fits B) (shut : Sealed B) :
    ∃ C, Plays B (chain i k) C ∧ Fits C ∧ Output C f i k ∧
      Adds B C (fun u => k ≠ (f i).val ∧ u.1 = lane f i k ∧ 0 < u.2) := by
  by_cases h : k = (f i).val
  · exact ⟨B, lost_chain shut (seed.2.1 h) seed.1, g,
      ⟨fun _ => seed.1 _ (by decide) le_rfl, fun e => (e h).elim⟩, fun _ hc => .inl hc⟩
  · obtain ⟨C, p, fit, r, a⟩ := live_chain (seed.2.2 h) g 401
    exact ⟨C, p, fit, ⟨fun e => (h e).elim, fun _ => r⟩, a.mono fun _ e => ⟨h, e⟩⟩

private theorem original (p : Plays B (chain i k) C) (ne : k ≠ l) {j} (hj : j ≤ 401)
    {u : PlacedCell} (hc : u ∈ C) (he : u.2.1 = wire i l j) : u ∈ B := by
  rcases p.source hc with h | h
  · exact h
  obtain ⟨a, ha, e⟩ := chain_colors h
  unfold wire at he e
  omega

private theorem preserve {a : ℕ} (p : Plays B (chain i k) C) (ne : k ≠ l) (hk : k < 3)
    (hl : l < 3) (ext : Adds B C (fun u => k ≠ (f i).val ∧ u.1 = lane f i k ∧ 0 < u.2))
    (on_ : l ≠ (f i).val) (h : Ready B (wire i l a) (lane f i l)) :
    Ready C (wire i l a) (lane f i l) := by
  apply h.keep p.subset
  apply ext.mono
  rintro u ⟨active, e, _⟩
  have := apart hk hl active on_ (.inr ne)
  omega

private theorem seed_keep (seed : Seed B f i l) (p : Plays B (chain i k) C) (ne : k ≠ l)
    (hk : k < 3) (hl : l < 3)
    (ext : Adds B C (fun u => k ≠ (f i).val ∧ u.1 = lane f i k ∧ 0 < u.2)) : Seed C f i l := by
  refine ⟨fun a ha hb u hu he => seed.1 a ha hb _ (original p ne hb hu he) he, ?_,
    fun h => preserve p ne hk hl ext h (seed.2.2 h)⟩
  rintro h u ⟨n, hu⟩ v hv
  obtain ⟨c, hc, e⟩ := seed.2.1 h u ⟨n, original p ne (Nat.zero_le 401) hu rfl⟩ v hv
  exact ⟨c, p.subset hc, e⟩

private theorem output_keep (out : Output B f i l) (p : Plays B (chain i k) C) (ne : k ≠ l)
    (hk : k < 3) (hl : l < 3)
    (ext : Adds B C (fun u => k ≠ (f i).val ∧ u.1 = lane f i k ∧ 0 < u.2)) : Output C f i l :=
  ⟨fun h _ hu he => out.1 h _ (original p ne le_rfl hu he) he,
    fun h => preserve p ne hk hl ext h (out.2 h)⟩

/-- Suppose `Fits B` holds, the tower is sealed and `Seed B f i k` holds for every `k < 3`.
There is a play of the three chains in order that preserves `Fits` and establishes `Output`
for all three ports. It adds cells only at positive heights in columns `12 * i + 4` through
`12 * i + 10`. -/
theorem layChains (h : ∀ k < 3, Seed B f i k) (g : Fits B) (shut : Sealed B) :
    ∃ C, Plays B (chain i 0 ++ chain i 1 ++ chain i 2) C ∧ Fits C ∧
      (∀ k < 3, Output C f i k) ∧ Adds B C (fun u => 12 * (i : ℤ) + 4 ≤ u.1 ∧
        u.1 ≤ 12 * (i : ℤ) + 10 ∧ 0 < u.2) := by
  obtain ⟨M, p, gm, r₀, a₀⟩ := layChain (h 0 (by decide)) g shut
  have h₁ := seed_keep (h 1 (by decide)) p (by decide) (by decide) (by decide) a₀
  have h₂ := seed_keep (h 2 (by decide)) p (by decide) (by decide) (by decide) a₀
  have lock := shut.mono p.subset
  obtain ⟨N, q, gn, r₁, a₁⟩ := layChain h₁ gm lock
  have h₂' := seed_keep h₂ q (by decide) (by decide) (by decide) a₁
  have r₀' := output_keep r₀ q (by decide) (by decide) (by decide) a₁
  obtain ⟨C, t, gc, r₂, a₂⟩ := layChain h₂' gn (lock.mono q.subset)
  refine ⟨C, (p.thenPlay q).thenPlay t, gc, ?_, ?_⟩
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact output_keep r₀' t (by decide) (by decide) (by decide) a₂
    · exact output_keep r₁ t (by decide) (by decide) (by decide) a₂
    · exact r₂
  · refine Adds.trans (Adds.trans (a₀.mono ?_) (a₁.mono ?_)) (a₂.mono ?_)
    all_goals
      rintro z ⟨_, he, hy⟩
      unfold lane at he
      split at he <;> omega

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
