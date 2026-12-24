/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to the two-color Tantrix rotation puzzle

This module proves `satDec_polyManyOneRed_twoColor`: SAT reduces to 2-TRP. The reduction composes
the repository's reduction from SAT to 3-COLOR (`Cslib.Complexity.Karp.reduceCol`) with a map from
graphs to boards made of `4 × 5` blocks of hexagons (`cross`, `count`, `low` and `high`). This map
is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity Karp PolynomialEncoding FrameLoop StreamScan

/-! ### Rotations indexed by position -/

private abbrev Tile := (ℕ × ℕ) × List ℕ

/-- If the tile `u` is the neighbor of `t` across edge `0`, `1` or `5`, then their joint edge has
one color when `t` is turned by `r` and `u` by `s`. -/
private abbrev Match (t : Tile) (r : ℕ) (u : Tile) (s : ℕ) : Prop :=
  (u.1.1 = t.1.1 + 1 ∧ u.1.2 = t.1.2 + 1 → colorAt t.2 r 0 = colorAt u.2 s 3) ∧
  (u.1.1 = t.1.1 + 1 ∧ u.1.2 = t.1.2 → colorAt t.2 r 1 = colorAt u.2 s 4) ∧
  (u.1.1 = t.1.1 ∧ u.1.2 = t.1.2 + 1 → colorAt t.2 r 5 = colorAt u.2 s 2)

/-- Turning the tile at each position `p` by `ρ p` solves the puzzle `l`. -/
private def Fits (l : List Tile) (ρ : ℕ × ℕ → ℕ) : Prop :=
  ∀ t ∈ l, ∀ u ∈ l, Match t (ρ t.1) u (ρ u.1)

private theorem feasible_iff {l : List Tile} (hl : (l.map Prod.fst).Nodup) :
    TantrixRotationPuzzleFeasible l ↔ ∃ ρ, Fits l ρ := by
  constructor
  · rintro ⟨rot, hr⟩
    refine ⟨fun p => rot ((l.map Prod.fst).idxOf p), fun t ht u hu => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    have idx (j : ℕ) (hj : j < l.length) : (l.map Prod.fst).idxOf l[j].1 = j := by
      have := hl.idxOf_getElem j (by simpa using hj)
      rwa [List.getElem_map] at this
    have h := hr j hj k hk
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at h
    simp only [idx]
    exact ⟨fun hp => h 0 (by decide) (by simp [edgeDir, hp]) (by simp [edgeDir, hp]),
      fun hp => h 1 (by decide) (by simp [edgeDir, hp]) (by simp [edgeDir, hp]),
      fun hp => h 5 (by decide) (by simp [edgeDir, hp]) (by simp [edgeDir, hp])⟩
  · rintro ⟨ρ, hρ⟩
    refine ⟨fun j => ρ (l.getD j ((0, 0), [])).1, fun j hj k hk e he hx hy => ?_⟩
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at hx hy ⊢
    have h₁ := hρ _ (List.getElem_mem hj) _ (List.getElem_mem hk)
    have h₂ := hρ _ (List.getElem_mem hk) _ (List.getElem_mem hj)
    interval_cases e <;> simp only [edgeDir] at hx hy
    · exact h₁.1 (by omega)
    · exact h₁.2.1 (by omega)
    · exact (h₂.2.2 (by omega)).symm
    · exact (h₂.1 (by omega)).symm
    · exact (h₂.2.1 (by omega)).symm
    · exact h₁.2.2 (by omega)

/-! ### Exhaustive search in a block

A block is a list of tiles at positions `(x, y)` with `x < 4` and `y < 5`. Its ports are edge `4` of
`(0, 2)`, edge `1` of `(3, 2)`, edge `2` of `(2, 0)` and edge `5` of `(2, 4)`. A signal at a port is
`true` for blue and `false` for red. -/

private def bit (b : Bool) : ℕ := if b then 2 else 0

/-- The tile `t`, turned by `r`, shows the signals `w` at the left, right, lower and upper port. -/
private abbrev Port (w : Bool × Bool × Bool × Bool) (t : Tile) (r : ℕ) : Prop :=
  (t.1 = (0, 2) → colorAt t.2 r 4 = bit w.1) ∧ (t.1 = (3, 2) → colorAt t.2 r 1 = bit w.2.1) ∧
  (t.1 = (2, 0) → colorAt t.2 r 2 = bit w.2.2.1) ∧ (t.1 = (2, 4) → colorAt t.2 r 5 = bit w.2.2.2)

/-- The block `G` has a solution with the signals `w`. A port without a tile accepts any signal. -/
private def Carries (G : List Tile) (w : Bool × Bool × Bool × Bool) : Prop :=
  ∃ ρ, Fits G ρ ∧ ∀ t ∈ G, Port w t (ρ t.1)

/-- Place the tiles one by one, keeping the rotations that fit the tiles already placed. -/
private def search (w : Bool × Bool × Bool × Bool) : List Tile → List (Tile × ℕ) → Bool
  | [], _ => true
  | t :: G, placed => (List.range 6).any fun r => decide (Port w t r) &&
      (placed.all fun u => decide (Match t r u.1 u.2 ∧ Match u.1 u.2 t r)) &&
      search w G ((t, r) :: placed)

private theorem search_iff (w : Bool × Bool × Bool × Bool) {G : List Tile}
    (hG : (G.map Prod.fst).Nodup) (placed : List (Tile × ℕ)) :
    search w G placed = true ↔ ∃ ρ, Fits G ρ ∧ (∀ t ∈ G, Port w t (ρ t.1)) ∧
      ∀ t ∈ G, ∀ u ∈ placed, Match t (ρ t.1) u.1 u.2 ∧ Match u.1 u.2 t (ρ t.1) := by
  induction G generalizing placed with
  | nil => simp [search, Fits]
  | cons t G ih =>
    rw [List.map_cons, List.nodup_cons] at hG
    simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, ih hG.2, Fits, List.forall_mem_cons]
    constructor
    · rintro ⟨r, -, ⟨hp, hm⟩, ρ, hf, hq, hd⟩
      have hs (u) (hu : u ∈ G) : Function.update ρ t.1 r u.1 = ρ u.1 :=
        Function.update_of_ne (fun he : u.1 = t.1 => hG.1 (he ▸ List.mem_map_of_mem hu)) _ _
      refine ⟨Function.update ρ t.1 r, ?_⟩
      rw [Function.update_self]
      exact ⟨⟨⟨by simp [Match], fun v hv => hs v hv ▸ (hd v hv).1.2⟩, fun u hu => hs u hu ▸
        ⟨(hd u hu).1.1, fun v hv => hs v hv ▸ hf u hu v hv⟩⟩, ⟨hp, fun u hu => hs u hu ▸ hq u hu⟩,
        hm, fun u hu => hs u hu ▸ (hd u hu).2⟩
    · rintro ⟨ρ, ⟨⟨-, hf⟩, hf'⟩, ⟨hp, hp'⟩, hd, hd'⟩
      have hc (s : List ℕ) (r e : ℕ) : colorAt s (r % 6) e = colorAt s r e := by simp [colorAt]
      refine ⟨ρ t.1 % 6, Nat.mod_lt _ (by decide), ?_, ρ, fun u hu => (hf' u hu).2, hp', ?_⟩ <;>
        simp only [Match, Port, hc]
      exacts [⟨hp, hd⟩, fun u hu => ⟨⟨(hf' u hu).1, hf u hu⟩, hd' u hu⟩]

/-! ### The blocks -/

private def red : List ℕ := [0, 0, 0, 0, 0, 0]
private def blue : List ℕ := [2, 2, 2, 2, 2, 2]

-- Two blue edges: adjacent, two steps apart, or opposite. A prime swaps the colors.
private def near : List ℕ := [2, 2, 0, 0, 0, 0]
private def near' : List ℕ := [0, 0, 2, 2, 2, 2]
private def far : List ℕ := [0, 2, 0, 0, 0, 2]
private def far' : List ℕ := [2, 0, 2, 2, 2, 0]
private def line : List ℕ := [2, 0, 0, 2, 0, 0]
private def line' : List ℕ := [0, 2, 2, 0, 2, 2]

-- The order in which a block lists its tiles keeps `search` short.

/-- A crossing at which the row signal and the column signal both pass. -/
private def cross : List Tile :=
  [((0, 2), line'), ((1, 3), line), ((1, 2), far), ((2, 3), line'), ((2, 4), near'),
    ((3, 4), near), ((2, 2), far'), ((3, 3), line), ((3, 2), far'), ((2, 1), line),
    ((1, 1), line'), ((2, 0), line')]

/-- A crossing at which the row signal passes and is added to the column signal. The two signals
cannot both be `true`. -/
private def count : List Tile :=
  [((2, 3), far'), ((2, 4), far'), ((1, 3), near'), ((0, 2), line'), ((1, 2), line'),
    ((2, 2), line), ((3, 2), line), ((2, 1), line), ((2, 0), line'), ((3, 4), blue)]

/-- The lower end of a column: its signal starts as `false`. -/
private def low : List Tile := [((2, 4), red)]

/-- The upper end of a column whose signal has to end as `true`. -/
private def high : List Tile := [((2, 0), blue)]

private def blocks : List (List Tile) := [cross, count, low, high, []]

/-- Every tile lies in the tile set `T₂`, and only tiles at the ports can touch another block. -/
private theorem blocks_shape : ∀ G ∈ blocks, (G.map Prod.fst).Nodup ∧ ∀ t ∈ G, t.2 ∈ tileSetTwo ∧
    t.1.1 < 4 ∧ t.1.2 < 5 ∧ (t.1.1 = 0 → t.1.2 = 2) ∧ (t.1.2 = 0 → t.1.1 = 2) ∧
    ¬(t.1.1 = 3 ∧ t.1.2 = 1) ∧ ¬(t.1.1 = 1 ∧ t.1.2 = 4) := by
  decide

private theorem carries_iff {G : List Tile} (hG : G ∈ blocks) (w : Bool × Bool × Bool × Bool) :
    Carries G w ↔ search w G [] = true := by
  simp [Carries, search_iff w (blocks_shape G hG).1]

private theorem cross_carries : ∀ a b c d, Carries cross (a, b, c, d) ↔ a = b ∧ c = d := by
  simp only [carries_iff (show cross ∈ blocks by decide)]
  decide +kernel

private theorem count_carries : ∀ a b c d,
    Carries count (a, b, c, d) ↔ a = b ∧ ¬(a ∧ c) ∧ d = (a || c) := by
  simp only [carries_iff (show count ∈ blocks by decide)]
  decide +kernel

private theorem low_carries : ∀ a b c d, Carries low (a, b, c, d) ↔ d = false := by
  simp only [carries_iff (show low ∈ blocks by decide)]
  decide +kernel

private theorem high_carries : ∀ a b c d, Carries high (a, b, c, d) ↔ c = true := by
  simp only [carries_iff (show high ∈ blocks by decide)]
  decide +kernel

/-! ### Boards of blocks -/

/-- The tile `t` of the block in column `i` and row `j`, moved to its place on the board. -/
private def place (i j : ℕ) (t : Tile) : Tile := ((4 * i + t.1.1, 5 * j + t.1.2), t.2)

/-- The board with block `K i j` in column `i < m` and row `j < n`. -/
private def board (m n : ℕ) (K : ℕ → ℕ → List Tile) : List Tile :=
  (List.range m).flatMap fun i => (List.range n).flatMap fun j => (K i j).map (place i j)

section Board

variable {m n : ℕ} {K : ℕ → ℕ → List Tile}

private theorem mem_board {u : Tile} :
    u ∈ board m n K ↔ ∃ i < m, ∃ j < n, ∃ t ∈ K i j, place i j t = u := by
  simp [board]

private theorem board_nodup (hK : ∀ i j, K i j ∈ blocks) :
    ((board m n K).map Prod.fst).Nodup := by
  have inj {i j i' j' : ℕ} {t u : Tile} (ht : t ∈ K i j) (hu : u ∈ K i' j')
      (h : (place i' j' u).1 = (place i j t).1) : i = i' ∧ j = j' := by
    have := (blocks_shape _ (hK i j)).2 t ht
    have := (blocks_shape _ (hK i' j')).2 u hu
    simp only [place, Prod.mk.injEq] at h
    omega
  simp only [board, List.map_flatMap, List.map_map]
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩, ?_⟩
  · have h := (blocks_shape _ (hK i j)).1.map (f := fun p => (4 * i + p.1, 5 * j + p.2))
      fun p q h => by simpa [Prod.ext_iff] using h
    simpa [Function.comp_def, place] using h
  · refine List.nodup_range.pairwise_of_forall_ne fun j _ j' _ hne p hp hp' => hne ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hp'
    exact (inj ht hu he).2
  · refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hne p hp hp' => hne ?_
    obtain ⟨j, -, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j', -, hp'⟩ := List.mem_flatMap.mp hp'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hp'
    exact (inj ht hu he).1

/-- A solution gives one signal per edge: `h x y` at the left edge of `(x, y)`, which is also the
right edge of `(x - 1, y)`, and `v x y` at the lower edge of `(x, y)`, which is also the upper edge
of `(x, y - 1)`. -/
private theorem exists_signals {l : List Tile} {ρ : ℕ × ℕ → ℕ} (hn : (l.map Prod.fst).Nodup)
    (hc : ∀ t ∈ l, t.2 ∈ tileSetTwo) (hf : Fits l ρ) :
    ∃ h v : ℕ → ℕ → Bool, ∀ t ∈ l,
      colorAt t.2 (ρ t.1) 4 = bit (h t.1.1 t.1.2) ∧
      colorAt t.2 (ρ t.1) 1 = bit (h (t.1.1 + 1) t.1.2) ∧
      colorAt t.2 (ρ t.1) 2 = bit (v t.1.1 t.1.2) ∧
      colorAt t.2 (ρ t.1) 5 = bit (v t.1.1 (t.1.2 + 1)) := by
  have two : ∀ s ∈ tileSetTwo, ∀ e < 6, s.getD e 0 = 0 ∨ s.getD e 0 = 2 := by decide
  have key {t : Tile} (ht : t ∈ l) {e : ℕ} {P : Prop} [Decidable P]
      (h : P ↔ colorAt t.2 (ρ t.1) e = 2) : colorAt t.2 (ρ t.1) e = bit (decide P) := by
    rcases two _ (hc t ht) ((e + ρ t.1) % 6) (Nat.mod_lt _ (by decide)) with h' | h' <;>
      · change colorAt t.2 (ρ t.1) e = _ at h'
        simp [bit, h, h']
  have inj {t u : Tile} (ht : t ∈ l) (hu : u ∈ l) (h₁ : t.1.1 = u.1.1) (h₂ : t.1.2 = u.1.2) :
      t = u := List.inj_on_of_nodup_map hn ht hu (Prod.ext h₁ h₂)
  refine ⟨fun x y => decide (∃ u ∈ l, u.1.1 = x ∧ u.1.2 = y ∧ colorAt u.2 (ρ u.1) 4 = 2 ∨
      u.1.1 + 1 = x ∧ u.1.2 = y ∧ colorAt u.2 (ρ u.1) 1 = 2),
    fun x y => decide (∃ u ∈ l, u.1.1 = x ∧ u.1.2 = y ∧ colorAt u.2 (ρ u.1) 2 = 2 ∨
      u.1.1 = x ∧ u.1.2 + 1 = y ∧ colorAt u.2 (ρ u.1) 5 = 2), fun t ht => ?_⟩
  beta_reduce
  refine ⟨key ht ⟨?_, fun h => ⟨t, ht, .inl ⟨rfl, rfl, h⟩⟩⟩,
    key ht ⟨?_, fun h => ⟨t, ht, .inr ⟨rfl, rfl, h⟩⟩⟩,
    key ht ⟨?_, fun h => ⟨t, ht, .inl ⟨rfl, rfl, h⟩⟩⟩,
    key ht ⟨?_, fun h => ⟨t, ht, .inr ⟨rfl, rfl, h⟩⟩⟩⟩ <;>
    rintro ⟨u, hu, ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩⟩
  · rwa [← inj hu ht h₁ h₂]
  · exact ((hf u hu t ht).2.1 ⟨h₁.symm, h₂.symm⟩).symm.trans h
  · exact ((hf t ht u hu).2.1 ⟨h₁, h₂⟩).trans h
  · rwa [← inj hu ht (by omega) h₂]
  · rwa [← inj hu ht h₁ h₂]
  · exact ((hf u hu t ht).2.2 ⟨h₁.symm, h₂.symm⟩).symm.trans h
  · exact ((hf t ht u hu).2.2 ⟨h₁, h₂⟩).trans h
  · rwa [← inj hu ht h₁ (by omega)]

/-- A board is solvable if and only if there are signals on the borders of its blocks that every
block carries. -/
private theorem board_fits_iff (hK : ∀ i j, K i j ∈ blocks) :
    (∃ ρ, Fits (board m n K) ρ) ↔ ∃ h v : ℕ → ℕ → Bool, ∀ i < m, ∀ j < n,
      Carries (K i j) (h i j, h (i + 1) j, v i j, v i (j + 1)) := by
  have hs (i j) (t) (ht : t ∈ K i j) := (blocks_shape _ (hK i j)).2 t ht
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨h, v, H⟩ := exists_signals (board_nodup hK) (fun u hu => by
      obtain ⟨i, -, j, -, t, ht, rfl⟩ := mem_board.mp hu
      exact (hs i j t ht).1) hρ
    refine ⟨fun i j => h (4 * i) (5 * j + 2), fun i j => v (4 * i + 2) (5 * j),
      fun i hi j hj => ⟨fun p => ρ (4 * i + p.1, 5 * j + p.2), fun t ht u hu => ?_, ?_⟩⟩
    · have hm (t) (ht : t ∈ K i j) := mem_board.mpr ⟨i, hi, j, hj, t, ht, rfl⟩
      simpa [Match, place, Nat.add_assoc] using hρ _ (hm t ht) _ (hm u hu)
    · rintro ⟨⟨x, y⟩, s⟩ ht
      have := H _ (mem_board.mpr ⟨i, hi, j, hj, _, ht, rfl⟩)
      simp only [place] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.mk.injEq] <;> rintro ⟨rfl, rfl⟩
      exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
  · rintro ⟨h, v, H⟩
    choose! ρ hρ hp using H
    refine ⟨fun p => ρ (p.1 / 4) (p.2 / 5) (p.1 % 4, p.2 % 5), fun t' ht' u' hu' => ?_⟩
    obtain ⟨i, hi, j, hj, t, ht, rfl⟩ := mem_board.mp ht'
    obtain ⟨i', hi', j', hj', u, hu, rfl⟩ := mem_board.mp hu'
    have ev {i j : ℕ} {t : Tile} (ht : t ∈ K i j) : ρ ((4 * i + t.1.1) / 4) ((5 * j + t.1.2) / 5)
        ((4 * i + t.1.1) % 4, (5 * j + t.1.2) % 5) = ρ i j t.1 := by
      have := hs i j t ht
      rw [show (4 * i + t.1.1) / 4 = i by omega, show (5 * j + t.1.2) / 5 = j by omega,
        show (4 * i + t.1.1) % 4 = t.1.1 by omega, show (5 * j + t.1.2) % 5 = t.1.2 by omega]
    have h₁ := hs i j t ht
    have h₂ := hs i' j' u hu
    have eq {p : ℕ × ℕ} {x y : ℕ} (h : p.1 = x ∧ p.2 = y) : p = (x, y) := Prod.ext h.1 h.2
    simp only [Match, place, ev ht, ev hu]
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := by omega
      exact (hρ i' hi j' hj t ht u hu).1 (by omega)
    · obtain rfl : j' = j := by omega
      obtain rfl | rfl : i' = i ∨ i' = i + 1 := by omega
      · exact (hρ i' hi j' hj t ht u hu).2.1 (by omega)
      · rw [(hp i hi j' hj t ht).2.1 (eq (by omega)), (hp _ hi' j' hj u hu).1 (eq (by omega))]
    · obtain rfl : i' = i := by omega
      obtain rfl | rfl : j' = j ∨ j' = j + 1 := by omega
      · exact (hρ i' hi j' hj t ht u hu).2.2 (by omega)
      · rw [(hp i' hi j hj t ht).2.2.2 (eq (by omega)),
          (hp i' hi _ hj' u hu).2.2.1 (eq (by omega))]

end Board

/-! ### Colorings and signals

Vertices and edges are numbered below `S`, and `E k` holds the ends of edge `k`. The signal of row
`3 * w + (c + 1)` says whether vertex `w` has color `c < 3`. Column `4 * k + 3` checks that vertex
`k` has exactly one color, and column `4 * k + q` with `q < 3` that at most one end of edge `k` has
color `q`. -/

section Signals

variable {S : ℕ} {E : ℕ → ℕ × ℕ}

/-- Column `4 * k + q` counts the signal of row `j`. -/
private def Marked (E : ℕ → ℕ × ℕ) (k q j : ℕ) : Prop :=
  if q = 3 then j = 3 * k + 1 ∨ j = 3 * k + 2 ∨ j = 3 * k + 3
  else j = 3 * (E k).1 + (q + 1) ∨ j = 3 * (E k).2 + (q + 1)

private instance instDecidableMarked (k q j : ℕ) : Decidable (Marked E k q j) := by
  unfold Marked
  infer_instance

/-- The block in column `4 * k + q` and row `j`. -/
private def block (S : ℕ) (E : ℕ → ℕ × ℕ) (k q j : ℕ) : List Tile :=
  if j = 0 then low else if j = 3 * S + 1 then if q = 3 then high else []
  else if Marked E k q j then count else cross

private theorem block_mem (k q j : ℕ) : block S E k q j ∈ blocks := by
  unfold block
  split_ifs <;> simp [blocks]

/-- The signals `h` and `v` on the borders of the blocks fit every block of the board. -/
private def Signals (S : ℕ) (E : ℕ → ℕ × ℕ) (h v : ℕ → ℕ → Bool) : Prop :=
  ∀ i < S * 4, ∀ j < 3 * S + 2,
    Carries (block S E (i / 4) (i % 4) j) (h i j, h (i + 1) j, v i j, v i (j + 1))

private theorem coloring_of_signals (hE : ∀ k, (E k).1 < S ∧ (E k).2 < S)
    {h v : ℕ → ℕ → Bool} (H : Signals S E h v) :
    ∃ f : ℕ → Fin 3, ∀ k < S, (E k).1 ≠ (E k).2 → f (E k).1 ≠ f (E k).2 := by
  have cell {i j : ℕ} (hi : i < S * 4) (h₀ : 0 < j) (h₁ : j ≤ 3 * S) : h i j = h (i + 1) j ∧
      ¬(Marked E (i / 4) (i % 4) j ∧ h i j ∧ v i j) ∧
      (v i (j + 1) ↔ v i j ∨ Marked E (i / 4) (i % 4) j ∧ h i j) := by
    have := H i hi j (by omega)
    rw [block, ite_eq_right (by omega), ite_eq_right (by omega)] at this
    split_ifs at this with hm
    · obtain ⟨h₁, h₂, h₃⟩ := (count_carries _ _ _ _).mp this
      exact ⟨h₁, fun h => h₂ h.2, by rw [h₃, Bool.or_eq_true, and_iff_right hm, or_comm]⟩
    · obtain ⟨h₁, h₂⟩ := (cross_carries _ _ _ _).mp this
      exact ⟨h₁, fun h => hm h.1, by rw [h₂, or_iff_left fun h => hm h.1]⟩
  have row {j : ℕ} (h₀ : 0 < j) (h₁ : j ≤ 3 * S) (i : ℕ) (hi : i < S * 4) : h i j = h 0 j := by
    induction i with
    | zero => rfl
    | succ i ih => rw [← (cell (by omega) h₀ h₁).1, ih (by omega)]
  have col {i : ℕ} (hi : i < S * 4) (j : ℕ) (hj : j ≤ 3 * S) :
      v i (j + 1) ↔ ∃ y, 0 < y ∧ y ≤ j ∧ Marked E (i / 4) (i % 4) y ∧ h 0 y := by
    induction j with
    | zero =>
      have := H i hi 0 (by omega)
      rw [block, ite_eq_left rfl, low_carries] at this
      simp only [this, Bool.false_eq_true, false_iff, not_exists]
      omega
    | succ j ih =>
      rw [(cell hi (by omega) hj).2.2, ih (by omega), row (by omega) hj i hi]
      constructor
      · rintro (⟨y, h₀, h₁, hy⟩ | hy)
        exacts [⟨y, h₀, by omega, hy⟩, ⟨j + 1, by omega, le_rfl, hy⟩]
      · rintro ⟨y, h₀, h₁, hy⟩
        obtain h₁ | rfl := Nat.le_succ_iff.mp h₁
        exacts [.inl ⟨y, h₀, h₁, hy⟩, .inr hy]
  have once {i x y : ℕ} (hi : i < S * 4) (h₀ : 0 < x) (hxy : x ≤ y) (hy : y + 1 ≤ 3 * S)
      (mx : Marked E (i / 4) (i % 4) x) (my : Marked E (i / 4) (i % 4) (y + 1))
      (bx : h 0 x) : ¬h 0 (y + 1) := fun b =>
    (cell hi (by omega) hy).2.1 ⟨my, by rwa [row (by omega) hy i hi],
      (col hi y (by omega)).mpr ⟨x, h₀, hxy, mx, bx⟩⟩
  let f (w : ℕ) : Fin 3 := if h 0 (3 * w + 1) then 0 else if h 0 (3 * w + 2) then 1 else 2
  have hf {w : ℕ} (hw : w < S) : h 0 (3 * w + (f w + 1)) := by
    have := H (4 * w + 3) (by omega) (3 * S + 1) (by omega)
    rw [block, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), high_carries,
      col (by omega) _ le_rfl, show (4 * w + 3) / 4 = w by omega,
      show (4 * w + 3) % 4 = 3 by omega] at this
    have : h 0 (3 * w + 1) ∨ h 0 (3 * w + 2) ∨ h 0 (3 * w + 3) := by
      obtain ⟨y, -, -, rfl | rfl | rfl, hy⟩ := this
      exacts [.inl hy, .inr (.inl hy), .inr (.inr hy)]
    by_cases h₁ : h 0 (3 * w + 1)
    · simp [f, h₁]
    · by_cases h₂ : h 0 (3 * w + 2)
      · simp [f, h₁, h₂]
      · simpa [f, h₁, h₂] using this
  refine ⟨f, fun k hk hne he => ?_⟩
  have hq := (f (E k).1).isLt
  have hk' := hE k
  have b₁ := hf hk'.1
  have b₂ := hf hk'.2
  rw [← he] at b₂
  have mark {y : ℕ} (hy : y = 3 * (E k).1 + (f (E k).1 + 1) ∨ y = 3 * (E k).2 + (f (E k).1 + 1)) :
      Marked E ((4 * k + f (E k).1) / 4) ((4 * k + f (E k).1) % 4) y := by
    rwa [show (4 * k + f (E k).1) / 4 = k by omega,
      show (4 * k + f (E k).1) % 4 = f (E k).1 by omega, Marked, ite_eq_right (by omega)]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact once (y := 3 * (E k).2 + f (E k).1) (by omega) (by omega) (by omega) (by omega)
      (mark (.inl rfl)) (mark (.inr rfl)) b₁ b₂
  · exact once (y := 3 * (E k).1 + f (E k).1) (by omega) (by omega) (by omega) (by omega)
      (mark (.inr rfl)) (mark (.inl rfl)) b₂ b₁

private theorem signals_of_coloring {f : ℕ → Fin 3}
    (hf : ∀ k < S, (E k).1 ≠ (E k).2 → f (E k).1 ≠ f (E k).2) : ∃ h v, Signals S E h v := by
  classical
  let X (j : ℕ) : Prop := ∃ w, j = 3 * w + (f w + 1)
  have once {i : ℕ} (hi : i < S * 4) {j y : ℕ} (hj : Marked E (i / 4) (i % 4) j) (xj : X j)
      (hy : Marked E (i / 4) (i % 4) y) (xy : X y) : j = y := by
    obtain ⟨w, rfl⟩ := xj
    obtain ⟨z, rfl⟩ := xy
    have hw := (f w).isLt
    have hz := (f z).isLt
    unfold Marked at hj hy
    split_ifs at hj hy with hq
    · obtain ⟨rfl, rfl⟩ : w = i / 4 ∧ z = i / 4 := by omega
      rfl
    · have hk := hf (i / 4) (by omega)
      have hwz : f w = f z := Fin.ext (by omega)
      by_contra hne
      rcases hj with hj | hj <;> rcases hy with hy | hy
      · omega
      · obtain ⟨rfl, rfl⟩ : w = (E (i / 4)).1 ∧ z = (E (i / 4)).2 := by omega
        exact hk (by omega) hwz
      · obtain ⟨rfl, rfl⟩ : w = (E (i / 4)).2 ∧ z = (E (i / 4)).1 := by omega
        exact hk (by omega) hwz.symm
      · omega
  refine ⟨fun _ j => decide (X j),
    fun i j => decide (∃ y < j, Marked E (i / 4) (i % 4) y ∧ X y), fun i hi j hj => ?_⟩
  unfold block
  split_ifs with h₀ h₁ hq hm
  · subst h₀
    rw [low_carries, decide_eq_false_iff_not]
    rintro ⟨y, hy, -, w, hw⟩
    omega
  · subst h₁
    have hw := (f (i / 4)).isLt
    rw [high_carries, decide_eq_true_eq]
    exact ⟨3 * (i / 4) + (f (i / 4) + 1), by omega, by rw [Marked, ite_eq_left hq]; omega, _, rfl⟩
  · exact ⟨fun _ => 0, by simp [Fits], by simp⟩
  · rw [count_carries, decide_eq_true_eq, decide_eq_true_eq]
    refine ⟨rfl, fun ⟨xj, y, hy, my, xy⟩ => hy.ne' (once hi hm xj my xy), ?_⟩
    rw [← Bool.decide_or, decide_eq_decide]
    constructor
    · rintro ⟨y, hy, my, xy⟩
      obtain hy | rfl := Nat.lt_succ_iff_lt_or_eq.mp hy
      exacts [.inr ⟨y, hy, my, xy⟩, .inl xy]
    · rintro (xj | ⟨y, hy, hh⟩)
      exacts [⟨j, by omega, hm, xj⟩, ⟨y, by omega, hh⟩]
  · rw [cross_carries]
    refine ⟨rfl, decide_eq_decide.mpr ⟨fun ⟨y, hy, hh⟩ => ⟨y, by omega, hh⟩, ?_⟩⟩
    rintro ⟨y, hy, my, xy⟩
    obtain hy | rfl := Nat.lt_succ_iff_lt_or_eq.mp hy
    exacts [⟨y, hy, my, xy⟩, (hm my).elim]

end Signals

/-! ### Reading the edges -/

private abbrev Bits := List Bool

/-- The bits after the first zero. -/
private def skip (s : Bits) : Bits := (s.dropWhile id).tail

/-- The ends of edge `k` of an encoded graph, read as the lengths of two runs of ones. Both are `0`
after the last edge. -/
private def ends (s : Bits) (k : ℕ) : ℕ × ℕ :=
  (((skip^[2 * k + 1] s).takeWhile id).length, ((skip^[2 * k + 2] s).takeWhile id).length)

private theorem ends_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) :
    ends (encodeE n es) k = es.getD k (0, 0) := by
  have hs (u : ℕ) (r : Bits) : skip (List.replicate u true ++ false :: r) = r := by
    induction u with
    | zero => rfl
    | succ u ih => exact ih
  have hc (e : ℕ × ℕ) (es : List (ℕ × ℕ)) : edgeBits (e :: es) =
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ false :: edgeBits es) := by
    simp [edgeBits]
  rw [ends, Function.iterate_succ_apply, Function.iterate_succ_apply, encodeE_eq, hs]
  induction es generalizing k with
  | nil =>
    have h (m : ℕ) : skip^[m] (edgeBits []) = [] := Function.iterate_fixed rfl m
    simp [h]
  | cons e es ih => cases k with
    | zero => simp [hc, hs]
    | succ k => simpa [Nat.mul_succ, hc, hs] using ih k

private theorem polySkip : IsPolyTime skip := by
  let step (p b : Bool) : Bool × Bits := if p then (true, [b]) else (!b, [])
  have h₁ (s : Bits) : scan step (fun _ => []) true s = s := by
    induction s with
    | nil => rfl
    | cons b s ih => exact congrArg (b :: ·) ih
  have h (s : Bits) : skip s = scan step (fun _ => []) false s := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b with
      | false => exact (h₁ s).symm
      | true => exact ih
  exact funext h ▸ polyScan _ _ _

private theorem polyEnds {x : Bits → Bits} {k : Bits → ℕ} (hx : IsPolyTime x) (hk : PolyCount k) :
    PolyCount (fun z => (ends (x z) (k z)).1) ∧ PolyCount (fun z => (ends (x z) (k z)).2) := by
  let step (p b : Bool) : Bool × Bits := if p && b then (true, [true]) else (false, [])
  have h₀ (s : Bits) : scan step (fun _ => []) false s = [] := by
    induction s with
    | nil => rfl
    | cons b s ih => exact ih
  have h (s : Bits) : s.takeWhile id = scan step (fun _ => []) true s := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b with
      | false => exact (h₀ s).symm
      | true => exact congrArg (true :: ·) ih
  have hl (s : Bits) : (skip s).length ≤ s.length := by
    have := (List.dropWhile_sublist (l := s) id).length_le
    rw [skip, List.length_tail]
    omega
  have hr (c : ℕ) : PolyCount fun z => ((skip^[2 * k z + c] (x z)).takeWhile id).length := by
    simp only [h]
    exact .length ((polyCountIterate polySkip hl
      (((PolyCount.const 2).mul hk).add (.const c)) hx).comp (polyScan _ _ _))
  exact ⟨hr 1, hr 2⟩

/-! ### Writing the board -/

private theorem polyPlace {i j : Bits → ℕ} (hi : PolyCount i) (hj : PolyCount j) (G : List Tile) :
    IsPolyTime fun z => bitEncode (G.map (place (i z) (j z))) := by
  induction G with
  | nil => exact polyConst _
  | cons t G ih =>
    have hx := (((PolyCount.const 4).mul hi).add (.const t.1.1)).binary
    have hy := (((PolyCount.const 5).mul hj).add (.const t.1.2)).binary
    exact polyPack (polyPack (polyPack hx hy) (polyConst (bitEncode t.2))) ih

/-- The code of the block in column `4 * k + q` and row `j`, for the graph encoded by `s`. -/
private def blockBits (s : Bits) (k q j : ℕ) : Bits :=
  bitEncode ((block s.length (ends s) k q j).map (place (4 * k + q) j))

private theorem polyBlockBits {x : Bits → Bits} {k q j : Bits → ℕ} (hx : IsPolyTime x)
    (hk : PolyCount k) (hq : PolyCount q) (hj : PolyCount j) :
    IsPolyTime fun z => blockBits (x z) (k z) (q z) (j z) := by
  have row {b c : Bits → ℕ} (hb : PolyCount b) (hc : PolyCount c) :
      IsPolyTime fun z => decide (j z = 3 * b z + c z) :=
    hj.eq (((PolyCount.const 3).mul hb).add hc)
  have hm : IsPolyTime fun z => decide (Marked (ends (x z)) (k z) (q z) (j z)) := by
    have he := polyEnds hx hk
    have hq' := hq.add (.const 1)
    convert polyIteB (hq.eq (.const 3))
      (combine Bool.or (row hk (.const 1))
        (combine Bool.or (row hk (.const 2)) (row hk (.const 3))))
      (combine Bool.or (row he.1 hq') (row he.2 hq')) using 2 with z
    by_cases h : q z = 3 <;> simp [Marked, h]
  have hp := polyPlace (((PolyCount.const 4).mul hk).add hq) hj
  convert polyIte (hj.eq (.const 0)) (hp low)
    (polyIte (row (.length hx) (.const 1)) (polyIte (hq.eq (.const 3)) (hp high) (hp []))
      (polyIte hm (hp count) (hp cross))) using 2 with z
  simp only [blockBits, block, decide_eq_true_eq]
  split_ifs <;> rfl

/-- The code of the board for the graph encoded by `s`. -/
private def emit (s : Bits) : Bits :=
  bitEncode (board (s.length * 4) (3 * s.length + 2) fun i j =>
    block s.length (ends s) (i / 4) (i % 4) j)

private theorem polyEmit : IsPolyTime emit := by
  have a := polyAfterFrame
  have f := polyFirstFrame
  have h := polyFlatMapRange (f := fun s j => blockBits (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length j)
    (((PolyCount.const 3).mul (.length (a.comp a))).add (.const 2))
    (polyBlockBits ((a.comp a).comp a) (.length ((a.comp a).comp f)) (.length (a.comp f))
      (.length f))
  have h := polyFlatMapRange (f := fun s q => (List.range (3 * (afterFrame s).length + 2)).flatMap
    fun j => blockBits (afterFrame s) (firstFrame s).length q j) (.const 4) h
  have h := polyFlatMapRange (f := fun s k => (List.range 4).flatMap fun q =>
    (List.range (3 * s.length + 2)).flatMap fun j => blockBits s k q j) (.length polyId) h
  have split {β : Type} (f : ℕ → List β) (m : ℕ) : (List.range (m * 4)).flatMap f =
      (List.range m).flatMap fun k => (List.range 4).flatMap fun q => f (4 * k + q) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ (n := m),
        List.flatMap_append, List.flatMap_singleton, List.flatMap_map, Nat.mul_comm]
  convert h using 2 with s
  rw [emit, board, split, PolyRaw.encode_flatMap]
  refine List.flatMap_congr fun k _ => ?_
  rw [PolyRaw.encode_flatMap]
  refine List.flatMap_congr fun q hq => ?_
  have hq := List.mem_range.mp hq
  rw [PolyRaw.encode_flatMap, show (4 * k + q) / 4 = k by omega, show (4 * k + q) % 4 = q by omega]
  rfl

/-! ### The reduction -/

private theorem emit_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = twoColorDec (emit (encodeE n es)) := by
  have hS : n < (encodeE n es).length ∧ es.length ≤ (encodeE n es).length := by
    have : es.length ≤ (edgeBits es).length := by
      simpa [edgeBits, List.length_flatMap] using
        List.length_le_sum_of_one_le (es.map fun e => e.1 + (e.2 + 1 + 1)) (by simp; omega)
    simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hE (k : ℕ) : (ends (encodeE n es) k).1 < (encodeE n es).length ∧
      (ends (encodeE n es) k).2 < (encodeE n es).length := by
    rw [ends_encodeE]
    by_cases hk : k < es.length
    · have := hb _ (List.getElem_mem hk)
      rw [List.getD_eq_getElem _ _ hk]
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      dsimp only
      omega
  have hK (i j : ℕ) := block_mem (S := (encodeE n es).length) (E := ends (encodeE n es))
    (i / 4) (i % 4) j
  have hn := board_nodup (m := (encodeE n es).length * 4) (n := 3 * (encodeE n es).length + 2) hK
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb,
    and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩]
  simp only [twoColorDec, emit, bitDecode_bitEncode, decide_eq_true_eq]
  rw [feasible_iff hn, board_fits_iff hK, and_iff_right]
  · constructor
    · rintro ⟨f, hf⟩
      refine signals_of_coloring (f := f) fun k _ hne => ?_
      rw [ends_encodeE] at hne ⊢
      by_cases hk : k < es.length
      · rw [List.getD_eq_getElem _ _ hk]
        exact hf _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega)] at hne
        exact (hne rfl).elim
    · rintro ⟨h, v, H⟩
      obtain ⟨f, hf⟩ := coloring_of_signals hE H
      refine ⟨f, fun e he => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
      have := hf k (by omega)
      rw [ends_encodeE, List.getD_eq_getElem _ _ hk] at this
      exact this (hb _ he).2.2
  · refine ⟨hn, fun u hu => ?_⟩
    obtain ⟨i, -, j, -, t, ht, rfl⟩ := mem_board.mp hu
    exact ⟨t.2, ((blocks_shape _ (hK i j)).2 t ht).1, 0, by decide, (List.rotate_zero _).symm⟩

/-- **SAT reduces to The two-color Tantrix rotation puzzle (2-TRP).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Baumeister and Rothe (2009). -/
public theorem satDec_polyManyOneRed_twoColor :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoColorDec := by
  refine ⟨emit ∘ reduceCol, isPolyTime_reduceCol.comp polyEmit, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, reduceCol]
  split
  · exact emit_correct fun e he => (colGood_colSt _).em_lt e (List.mem_reverse.mp he)
  · exact emit_correct (by decide)

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
