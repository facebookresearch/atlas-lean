/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Diagram
public import CSLibExt.Complexity.NPComplete.Kingdomino.Rail

/-!
# A legal tiling from a proper three-coloring

After each block the rail extends two cells beyond the next multiple of twelve. Each
exposed terminal still has four columns of its own, so all subsequent blocks leave it
available for the edge tests.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

open Local

variable {B C : List PlacedCell} {i n : ℕ} {f : ℕ → Fin 3}

private theorem extend (p : Plays [] (start ++ (List.range i).flatMap block) B)
    (g : Fits B) (front : Front B (12 * i + 2)) (supply : Supply B i f) :
    ∃ C, Plays B (block i) C ∧ Fits C ∧ Front C (12 * ((i + 1 : ℕ) : ℤ) + 2) ∧
      Supply C (i + 1) f := by
  obtain ⟨M, railPlay, fitM, reach, cover, horiz⟩ := extendRail front g 6
  have space : Space M i := by
    constructor
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      simp only [rail, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;>
        simp only [put, shift, ink, ↓reduceIte, Nat.zero_mod] <;>
        apply cover <;> omega
    · intro c hc hx
      rcases horiz _ hc with h | h
      · have := front.2.2 c h; omega
      · omega
  have prior : Prior M i := by
    intro c hc
    rcases railPlay.source hc with old | new
    · exact prior_blocks p c old
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp new
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    left
    rcases h with e | e <;> rw [e] <;> decide
  obtain ⟨N, corePlay, fitN, seeds, rect⟩ := layCore f fitM space prior
  obtain ⟨_, st, bl⟩ := plays_append.mp p
  have lock := (sealed_start st).mono ((bl.thenPlay railPlay).thenPlay corePlay).subset
  obtain ⟨C, chains, fitC, out, strip⟩ := layChains seeds fitN lock
  have full : Plays B (block i) C := (railPlay.thenPlay corePlay).thenPlay chains
  have adds := rect.trans strip
  refine ⟨C, full, fitC, ?_, ?_⟩
  · have sub := (corePlay.thenPlay chains).subset
    rw [show 12 * ((i + 1 : ℕ) : ℤ) + 2 = 12 * i + 2 + 2 * ((6 : ℕ) : ℤ) by omega]
    refine ⟨reach.1, sub reach.2.1, ?_⟩
    intro c hc
    rcases adds c hc with h | h
    · exact reach.2.2 c h
    · omega
  · intro j hj k hk
    by_cases e : j = i
    · subst j; exact out k hk
    obtain ⟨a, r⟩ := supply j (by omega) k hk
    constructor
    · intro h c hc he
      rcases full.source hc with old | new
      · exact a h _ old he
      have hcol := block_colors new
      have hw : Zone j (wire j k 401) := (wire_zone hk le_rfl).1
      unfold Zone at hcol hw
      omega
    · intro h
      apply (r h).keep full.subset
      refine Adds.trans (B := M) (horiz.mono ?_) (adds.mono ?_)
      · exact fun _ h => .inr (.inr h.le)
      · intro u hu
        unfold lane; split <;> omega

/-- For any coloring `f`, there exists a play from the empty board of `start` and the first `n`
blocks in order, ending on a board `B` with `Fits B`, `Front B (12 * n + 2)`, and
`Supply B n f`. -/
theorem prepare (n : ℕ) (f : ℕ → Fin 3) :
    ∃ B, Plays [] (start ++ (List.range n).flatMap block) B ∧ Fits B ∧
      Front B (12 * n + 2) ∧ Supply B n f := by
  induction n with
  | zero =>
    obtain ⟨B, p, h, g⟩ := beginRail
    exact ⟨B, by simpa using p, h, by simpa using g, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    obtain ⟨B, p, g, front, s⟩ := ih
    obtain ⟨C, q, h, new, r⟩ := extend p g front s
    refine ⟨C, ?_, h, new, r⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    exact p.thenPlay q

/-- **Completeness.** If the edge list has in-range endpoints and a proper three-coloring,
there is a legal K-tiling attaining the prescribed score. -/
theorem feasible_of_coloring {es : List (ℕ × ℕ)} (f : ℕ → Fin 3)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ f e.1 ≠ f e.2) :
    KingdominoFeasible (instanceOf n es) := by
  obtain ⟨B, p, g, _, s⟩ := prepare n f
  obtain ⟨_, st, q⟩ := plays_append.mp p
  obtain ⟨D, t, h⟩ := runChecks (j := 0) g ((sealed_start st).mono q.subset) s
    (prior_blocks p).fresh he
  exact (feasible_ceiling_iff (tagged_tape n es)).mpr ⟨D, p.thenPlay t, h.2⟩

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
