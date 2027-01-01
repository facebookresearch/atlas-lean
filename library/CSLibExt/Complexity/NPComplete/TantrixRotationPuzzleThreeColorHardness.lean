/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColorsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeListCheck
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to the three-color Tantrix rotation puzzle

This module proves `satDec_polyManyOneRed_threeColor`: SAT reduces to 3-TRP. The reduction composes
the repository's reductions from SAT to 3-COLOR (`Cslib.Complexity.Karp.reduceCol`) and from
3-COLOR to GRAPH COLORING (`GraphColoring.Transducer.convF`) with a map from graphs to puzzles made
of `5 × 6` blocks of hexagons (`puzzle`). This map is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open GraphColoring.EdgeListCheck (joinsRaw isPolyTime_joinsRaw anyF_joinsRaw)
open GraphColoring.Hardness
open GraphColoring.Transducer (convF isPolyTime_convF)

/-! ### Rotations as a function of the position -/

private abbrev Tile := (ℕ × ℕ) × List ℕ

/-- If `t` is the neighbor of `s` across edge `0`, `1` or `5` of `s`, then `s` turned by `p` and
`t` turned by `q` show the same color at their joint edge. -/
private abbrev Agree (s t : Tile) (p q : ℕ) : Prop :=
  (t.1.1 = s.1.1 + 1 ∧ t.1.2 = s.1.2 + 1 → colorAt s.2 p 0 = colorAt t.2 q 3) ∧
  (t.1.1 = s.1.1 + 1 ∧ t.1.2 = s.1.2 → colorAt s.2 p 1 = colorAt t.2 q 4) ∧
  (t.1.1 = s.1.1 ∧ t.1.2 = s.1.2 + 1 → colorAt s.2 p 5 = colorAt t.2 q 2)

/-- Turning the tile at each position `x` by `f x` solves the puzzle `i`. -/
private def Solves (i : TantrixRotationPuzzleInstance) (f : ℕ × ℕ → ℕ) : Prop :=
  ∀ s ∈ i, ∀ t ∈ i, Agree s t (f s.1) (f t.1)

private theorem feasible_iff {i : TantrixRotationPuzzleInstance} (hi : (i.map Prod.fst).Nodup) :
    TantrixRotationPuzzleFeasible i ↔ ∃ f, Solves i f := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun x => r ((i.map Prod.fst).idxOf x), fun s hs t ht => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    have idx (j : ℕ) (hj : j < i.length) : (i.map Prod.fst).idxOf i[j].1 = j := by
      rw [← List.getElem_map Prod.fst, hi.idxOf_getElem j]
      simpa using hj
    have h := hr j hj k hk
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at h
    simp only [idx]
    exact ⟨fun h' => h 0 (by decide) (by simp [edgeDir, h']) (by simp [edgeDir, h']),
      fun h' => h 1 (by decide) (by simp [edgeDir, h']) (by simp [edgeDir, h']),
      fun h' => h 5 (by decide) (by simp [edgeDir, h']) (by simp [edgeDir, h'])⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun j => f (i.getD j ((0, 0), [])).1, fun j hj k hk e he h₁ h₂ => ?_⟩
    simp only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at *
    have h := hf _ (List.getElem_mem hj) _ (List.getElem_mem hk)
    have h' := hf _ (List.getElem_mem hk) _ (List.getElem_mem hj)
    interval_cases e <;> simp only [edgeDir] at h₁ h₂
    exacts [h.1 (by omega), h.2.1 (by omega), (h'.2.2 (by omega)).symm, (h'.1 (by omega)).symm,
      (h'.2.1 (by omega)).symm, h.2.2 (by omega)]

/-! ### Exhaustive search -/

/-- Whether the tiles `L` can be turned, one after the other, so that they agree with each other and
with the turned tiles `D` already placed, and so that all the turned tiles pass the test `P`. -/
private def search (P : List (Tile × ℕ) → Bool) : List Tile → List (Tile × ℕ) → Bool
  | [], D => P D
  | t :: L, D => (List.range 6).any fun r =>
      (D.all fun s => decide (Agree s.1 t s.2 r ∧ Agree t s.1 r s.2)) && search P L ((t, r) :: D)

private theorem search_iff {P : List (Tile × ℕ) → Bool} {L : List Tile}
    (hL : (L.map Prod.fst).Nodup) (D : List (Tile × ℕ)) :
    search P L D = true ↔ ∃ f : ℕ × ℕ → ℕ, (∀ x, f x < 6) ∧ Solves L f ∧
      (∀ t ∈ L, ∀ s ∈ D, Agree s.1 t s.2 (f t.1) ∧ Agree t s.1 (f t.1) s.2) ∧
      P ((L.map fun t => (t, f t.1)).reverse ++ D) = true := by
  induction L generalizing D with
  | nil =>
    exact ⟨fun h => ⟨fun _ => 0, by simp, by simp [Solves], by simp, h⟩, fun ⟨_, _, _, _, h⟩ => h⟩
  | cons t L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, ih hL.2, Solves, List.forall_mem_cons, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]
    constructor
    · rintro ⟨r, hr, hD, f, hf, hs, hLD, hP⟩
      have hu (s) (hs : s ∈ L) : Function.update f t.1 r s.1 = f s.1 :=
        Function.update_of_ne (fun e : s.1 = t.1 => hL.1 (e ▸ List.mem_map_of_mem hs)) _ _
      refine ⟨Function.update f t.1 r, fun x => ?_, ?_, ?_, ?_⟩
      · rw [Function.update_apply]
        split_ifs
        exacts [hr, hf x]
      · rw [Function.update_self]
        exact ⟨⟨by simp [Agree], fun s hs => hu s hs ▸ (hLD s hs).1.1⟩,
          fun s hs' => hu s hs' ▸ ⟨(hLD s hs').1.2, fun u hu' => hu u hu' ▸ hs s hs' u hu'⟩⟩
      · rw [Function.update_self]
        exact ⟨hD, fun s hs => hu s hs ▸ (hLD s hs).2⟩
      · have h : (L.map fun s => (s, Function.update f t.1 r s.1)) = L.map fun s => (s, f s.1) :=
          List.map_congr_left fun s hs => by rw [hu s hs]
        rwa [Function.update_self, h]
    · rintro ⟨f, hf, ⟨⟨-, h₁⟩, h₂⟩, ⟨h₃, h₄⟩, hP⟩
      exact ⟨f t.1, hf _, h₃, f, hf, fun s hs => (h₂ s hs).2,
        fun s hs => ⟨⟨h₁ s hs, (h₂ s hs).1⟩, h₄ s hs⟩, hP⟩

/-! ### Blocks -/

/-- The three kinds of blocks. A block carries one color from left to right and one from bottom to
top. A block of kind `cross` allows any two colors, one of kind `same` two equal colors, and one of
kind `differ` two different colors. -/
private inductive Kind | cross | same | differ

/-- Whether a block allows the color `x` from left to right and the color `y` from bottom to top. -/
private def Kind.allows : Kind → ℕ → ℕ → Bool
  | cross, _, _ => true
  | same, x, y => x == y
  | differ, x, y => x != y

-- Three lines that join adjacent edges, and the mirror image.
private def turns : List ℕ := [0, 0, 1, 1, 2, 2]
private def turns' : List ℕ := [0, 0, 2, 2, 1, 1]

-- A straight line whose color is the index, and two lines that join adjacent edges (`tight`) or
-- edges two steps apart (`wide`).
private def tight₀ : List ℕ := [1, 1, 0, 2, 2, 0]
private def tight₁ : List ℕ := [0, 0, 1, 2, 2, 1]
private def wide₀ : List ℕ := [1, 2, 0, 2, 1, 0]

/-- The tiles at the left and at the right end of a block. -/
private def Kind.ends : Kind → List ℕ × List ℕ
  | cross => (tight₀, tight₀)
  | same => (turns', turns)
  | differ => (turns, turns')

/-- The fourteen tiles of a block, in an order that keeps `search` short. -/
private def block (k : Kind) : List Tile :=
  [((0, 2), k.ends.1), ((1, 3), turns), ((0, 1), turns'), ((1, 1), wide₀), ((2, 4), wide₀),
    ((2, 3), wide₀), ((2, 2), tight₀), ((2, 1), tight₁), ((3, 3), tight₁), ((3, 1), turns'),
    ((4, 3), turns), ((4, 2), k.ends.2), ((2, 0), tight₁), ((2, 5), tight₀)]

-- The colors at the left, right, lower and upper end of a block whose tiles are turned by `f`.
private def left (k : Kind) (f : ℕ × ℕ → ℕ) : ℕ := colorAt k.ends.1 (f (0, 2)) 4
private def right (k : Kind) (f : ℕ × ℕ → ℕ) : ℕ := colorAt k.ends.2 (f (4, 2)) 1
private def lower (f : ℕ × ℕ → ℕ) : ℕ := colorAt tight₁ (f (2, 0)) 2
private def upper (f : ℕ × ℕ → ℕ) : ℕ := colorAt tight₀ (f (2, 5)) 5

/-- In the turned block `D`, the left and right ends show one color, the lower and upper ends show
one color, and these two colors pass the test `P`. -/
private def carries (P : ℕ → ℕ → Bool) (D : List (Tile × ℕ)) : Bool :=
  let c (x : ℕ × ℕ) (e : ℕ) : ℕ := (D.find? (·.1.1 = x)).elim 0 fun s => colorAt s.1.2 s.2 e
  c (4, 2) 1 == c (0, 2) 4 && c (2, 5) 5 == c (2, 0) 2 && P (c (0, 2) 4) (c (2, 0) 2)

-- The next two theorems run `search` on each kind of block.
private theorem search_allows (k : Kind) :
    search (fun D => !carries (fun x y => x < 3 && k.allows x y) D) (block k) [] = false := by
  cases k <;> decide +kernel

private theorem search_colors (k : Kind) : ∀ x < 3, ∀ y < 3, k.allows x y = true →
    search (carries fun x' y' => x' == x && y' == y) (block k) [] = true := by
  cases k <;> decide +kernel

private theorem nodup_block (k : Kind) : ((block k).map Prod.fst).Nodup := by
  cases k <;> decide

/-- In every solution of a block, the left and right ends show one color, the lower and upper ends
show one color, and the block allows these two colors. -/
private theorem ends_of_solves {k : Kind} {f : ℕ × ℕ → ℕ} (h : Solves (block k) f) :
    right k f = left k f ∧ upper f = lower f ∧ left k f < 3 ∧
      k.allows (left k f) (lower f) = true := by
  have hc (s : List ℕ) (p e : ℕ) : colorAt s (p % 6) e = colorAt s p e := by simp [colorAt]
  let g (x : ℕ × ℕ) : ℕ := f x % 6
  have hg : carries (fun x y => x < 3 && k.allows x y)
      (((block k).map fun t => (t, g t.1)).reverse ++ []) = true := by
    by_contra hg
    refine Bool.false_ne_true ((search_allows k).symm.trans ((search_iff (nodup_block k) []).mpr
      ⟨g, fun x => Nat.mod_lt _ (by decide), fun s hs t ht => ?_, by simp, by simpa using hg⟩))
    simpa only [Agree, g, hc] using h s hs t ht
  have : (right k g == left k g && upper g == lower g &&
    (left k g < 3 && k.allows (left k g) (lower g))) = true := hg
  simpa [left, right, lower, upper, g, hc, and_assoc] using this

/-- Every two colors that a block allows are the colors at its ends in some solution. -/
private theorem exists_solves {k : Kind} {x y : ℕ} (hx : x < 3) (hy : y < 3)
    (h : k.allows x y = true) : ∃ f, Solves (block k) f ∧ left k f = x ∧ right k f = x ∧
      lower f = y ∧ upper f = y := by
  obtain ⟨f, -, hf, -, hc⟩ := (search_iff (nodup_block k) []).mp (search_colors k x hx y hy h)
  have : (right k f == left k f && upper f == lower f && (left k f == x && lower f == y)) = true :=
    hc
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨hr, hu⟩, hl, hd⟩ := this
  exact ⟨f, hf, hl, hr.trans hl, hd, hu.trans hd⟩

/-! ### Puzzles -/

/-- The tile `t` of the block in row `i` and column `j`, moved to its place in the puzzle. -/
private def place (i j : ℕ) (t : Tile) : Tile := ((5 * j + t.1.1, 6 * i + t.1.2), t.2)

/-- The puzzle of `n` rows and `n` columns of blocks with a block of kind `K i j` in row `i` and
column `j`. -/
private def puzzle (n : ℕ) (K : ℕ → ℕ → Kind) : TantrixRotationPuzzleInstance :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j => (block (K i j)).map (place i j)

section Puzzle

variable {n : ℕ} {K : ℕ → ℕ → Kind}

private theorem mem_puzzle {t : Tile} :
    t ∈ puzzle n K ↔ ∃ i < n, ∃ j < n, ∃ s ∈ block (K i j), place i j s = t := by
  simp [puzzle]

/-- Every tile lies in the tile set `T₃`, and only the end tiles can touch another block. -/
private theorem block_shape (k : Kind) : ∀ t ∈ block k, IsTantrixTile t.2 ∧ (∀ c ∈ t.2, c < 3) ∧
    t.1.1 < 5 ∧ t.1.2 < 6 ∧ (t.1.1 = 0 → t.1.2 ≤ 2) ∧ (t.1.1 = 4 → 2 ≤ t.1.2) ∧
    (t.1.2 = 0 → t.1.1 = 2) ∧ (t.1.2 = 5 → t.1.1 = 2) := by
  unfold IsTantrixTile
  cases k <;> decide

private theorem block_ends (k : Kind) : ∀ t ∈ block k,
    (t.1 = (0, 2) → t.2 = k.ends.1) ∧ (t.1 = (4, 2) → t.2 = k.ends.2) ∧
    (t.1 = (2, 0) → t.2 = tight₁) ∧ (t.1 = (2, 5) → t.2 = tight₀) := by
  cases k <;> decide

private theorem wellFormedThree_puzzle (n : ℕ) (K : ℕ → ℕ → Kind) :
    WellFormedThree (puzzle n K) := by
  have inj {i j i' j' : ℕ} {s t : Tile} (hs : s ∈ block (K i j)) (ht : t ∈ block (K i' j'))
      (h : (place i' j' t).1 = (place i j s).1) : i = i' ∧ j = j' := by
    have := block_shape _ s hs
    have := block_shape _ t ht
    simp only [place, Prod.mk.injEq] at h
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [puzzle, List.map_flatMap, List.map_map]
    refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩, ?_⟩
    · have := (nodup_block (K i j)).map (f := fun x => (5 * j + x.1, 6 * i + x.2))
        fun x y h => by simpa [Prod.ext_iff] using h
      simpa [place, Function.comp_def] using this
    · refine List.nodup_range.imp fun {j j'} hne x hx hx' => hne ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, ht, h⟩ := List.mem_map.mp hx'
      exact (inj hs ht h).2
    · refine List.nodup_range.imp fun {i i'} hne x hx hx' => hne ?_
      obtain ⟨j, -, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨j', -, hx'⟩ := List.mem_flatMap.mp hx'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      obtain ⟨t, ht, h⟩ := List.mem_map.mp hx'
      exact (inj hs ht h).1
  all_goals
    intro t ht
    obtain ⟨i, -, j, -, s, hs, rfl⟩ := mem_puzzle.mp ht
  exacts [(block_shape _ s hs).1, (block_shape _ s hs).2.1]

/-- If the diagonal blocks are of kind `same`, then a solution of the puzzle gives the numbers below
`n` colors such that each block allows the colors of its row and its column. -/
private theorem exists_colors (hK : ∀ i, K i i = .same) {f : ℕ × ℕ → ℕ}
    (hf : Solves (puzzle n K) f) :
    ∃ c : ℕ → Fin 3, ∀ i < n, ∀ j < n, (K i j).allows (c i) (c j) = true := by
  let g (i j : ℕ) (x : ℕ × ℕ) : ℕ := f (5 * j + x.1, 6 * i + x.2)
  have hm {i j : ℕ} (hi : i < n) (hj : j < n) {t : Tile} (ht : t ∈ block (K i j)) :
      place i j t ∈ puzzle n K := mem_puzzle.mpr ⟨i, hi, j, hj, t, ht, rfl⟩
  have hg {i j : ℕ} (hi : i < n) (hj : j < n) :=
    ends_of_solves (k := K i j) (f := g i j) fun s hs t ht => by
      simpa [Agree, place, Nat.add_assoc] using hf _ (hm hi hj hs) _ (hm hi hj ht)
  have hl {i j : ℕ} (hi : i < n) (hj : j < n) : left (K i j) (g i j) = left (K i 0) (g i 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega), ← (hg hi (by omega : j < n)).1]
      exact ((hf _ (hm hi (by omega) (t := ((4, 2), (K i j).ends.2)) (by simp [block])) _
        (hm hi hj (t := ((0, 2), (K i (j + 1)).ends.1)) (by simp [block]))).2.1
          (by simp [place]; omega)).symm
  have hd {i j : ℕ} (hi : i < n) (hj : j < n) : lower (g i j) = lower (g 0 j) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega), ← (hg (by omega : i < n) hj).2.1]
      exact ((hf _ (hm (by omega) hj (t := ((2, 5), tight₀)) (by simp [block])) _
        (hm hi hj (t := ((2, 0), tight₁)) (by simp [block]))).2.2 (by simp [place]; omega)).symm
  have hs {i j : ℕ} (hi : i < n) (hj : j < n) :
      (K i j).allows (left (K i 0) (g i 0)) (lower (g 0 j)) = true := by
    simpa only [hl hi hj, hd hi hj] using (hg hi hj).2.2.2
  have hc {j : ℕ} (hj : j < n) : lower (g 0 j) = left (K j 0) (g j 0) := by
    have h := hs hj hj
    rw [hK] at h
    exact (eq_of_beq h).symm
  have h3 {i : ℕ} (hi : i < n) : left (K i 0) (g i 0) % 3 = left (K i 0) (g i 0) :=
    Nat.mod_eq_of_lt (hg hi (by omega)).2.2.1
  refine ⟨fun i => Fin.ofNat 3 (left (K i 0) (g i 0)), fun i hi j hj => ?_⟩
  simpa only [Fin.val_ofNat, h3 hi, h3 hj, hc hj] using hs hi hj

/-- If the numbers below `n` have colors such that each block allows the colors of its row and its
column, then the puzzle has a solution. -/
private theorem exists_solves_puzzle {c : ℕ → Fin 3}
    (hc : ∀ i < n, ∀ j < n, (K i j).allows (c i) (c j) = true) : ∃ f, Solves (puzzle n K) f := by
  have := fun i (hi : i < n) j (hj : j < n) =>
    exists_solves (c i).isLt (c j).isLt (hc i hi j hj)
  choose! g hg using this
  refine ⟨fun x => g (x.2 / 6) (x.1 / 5) (x.1 % 5, x.2 % 6), fun s' hs' t' ht' => ?_⟩
  obtain ⟨i, hi, j, hj, s, hs, rfl⟩ := mem_puzzle.mp hs'
  obtain ⟨i', hi', j', hj', t, ht, rfl⟩ := mem_puzzle.mp ht'
  obtain ⟨hf, -, hr, -, hu⟩ := hg i hi j hj
  obtain ⟨-, hl, -, hd, -⟩ := hg i' hi' j' hj'
  have hs₁ := block_shape _ s hs
  have ht₁ := block_shape _ t ht
  have hs₂ := block_ends _ s hs
  have ht₂ := block_ends _ t ht
  have ev {i j : ℕ} {t : Tile} (h : t.1.1 < 5 ∧ t.1.2 < 6) :
      g ((6 * i + t.1.2) / 6) ((5 * j + t.1.1) / 5)
        ((5 * j + t.1.1) % 5, (6 * i + t.1.2) % 6) = g i j t.1 := by
    rw [show (6 * i + t.1.2) / 6 = i by omega, show (5 * j + t.1.1) / 5 = j by omega,
      show (6 * i + t.1.2) % 6 = t.1.2 by omega, show (5 * j + t.1.1) % 5 = t.1.1 by omega]
  have eq {x : ℕ × ℕ} {a b : ℕ} (h : x.1 = a ∧ x.2 = b) : x = (a, b) := Prod.ext h.1 h.2
  simp only [Agree, place, ev ⟨hs₁.2.2.1, hs₁.2.2.2.1⟩, ev ⟨ht₁.2.2.1, ht₁.2.2.2.1⟩]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := by omega
    exact (hf s hs t ht).1 (by omega)
  · obtain rfl : i' = i := by omega
    obtain rfl | rfl : j' = j ∨ j' = j + 1 := by omega
    · exact (hf s hs t ht).2.1 (by omega)
    · have h₁ : s.1 = (4, 2) := eq (by omega)
      have h₂ : t.1 = (0, 2) := eq (by omega)
      rw [hs₂.2.1 h₁, ht₂.1 h₂, h₁, h₂]
      exact hr.trans hl.symm
  · obtain rfl : j' = j := by omega
    obtain rfl | rfl : i' = i ∨ i' = i + 1 := by omega
    · exact (hf s hs t ht).2.2 (by omega)
    · have h₁ : s.1 = (2, 5) := eq (by omega)
      have h₂ : t.1 = (2, 0) := eq (by omega)
      rw [hs₂.2.2.2 h₁, ht₂.2.2.1 h₂, h₁, h₂]
      exact hu.trans hd.symm

end Puzzle

/-! ### Graphs -/

/-- The kind of the block for the vertices `i` and `j` of the graph with edge list `E`. -/
private def kind (E : List (ℕ × ℕ)) (i j : ℕ) : Kind :=
  if i = j then .same else if (i, j) ∈ E ∨ (j, i) ∈ E then .differ else .cross

/-- The puzzle of a graph is feasible if and only if the graph has a proper 3-coloring. -/
private theorem feasible_iff_colProper {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    TantrixRotationPuzzleFeasible (puzzle n (kind E)) ↔ ∃ c, ColProper c E := by
  rw [feasible_iff (wellFormedThree_puzzle n _).1.1]
  refine ⟨fun ⟨_, hf⟩ => (exists_colors (by simp [kind]) hf).imp fun c h e he => ?_,
    fun ⟨c, h⟩ => exists_solves_puzzle (c := c) fun i _ j _ => ?_⟩
  · obtain ⟨h₁, h₂, hne⟩ := hE e he
    simpa [kind, hne, he, Kind.allows, Fin.val_inj] using h e.1 h₁ e.2 h₂
  · unfold kind
    split_ifs with h₁ h₂
    · simp [h₁, Kind.allows]
    · simpa [Kind.allows, Fin.val_inj] using h₂.elim (h (i, j)) fun h' => (h (j, i) h').symm
    · rfl

/-! ### The reduction -/

private theorem polyBlock (k : Kind) {i j : List Bool → ℕ} (hi : PolyCount i) (hj : PolyCount j) :
    IsPolyTime fun x => bitEncode ((block k).map (place (i x) (j x))) := by
  induction block k with
  | nil => exact polyConst []
  | cons t L ih =>
    have hx := (((PolyCount.const 5).mul hj).add (PolyCount.const t.1.1)).binary
    have hy := (((PolyCount.const 6).mul hi).add (PolyCount.const t.1.2)).binary
    exact polyAppend ((polyPack (polyPack hx hy) (polyConst (bitEncode t.2))).comp polyDelimit) ih

/-- The code of the block for the vertices `i` and `j` of the graph whose edge list has the code
`E`. -/
private def emit (E : List Bool) (i j : ℕ) : List Bool :=
  if decide (i = j) then bitEncode ((block .same).map (place i j)) else
    if anyF joinsRaw (delimit (bitEncode i) ++ bitEncode j) E then
      bitEncode ((block .differ).map (place i j))
    else bitEncode ((block .cross).map (place i j))

private theorem emit_eq {x : List Bool} {E : List (ℕ × ℕ)} (h : bitDecode x = some E) (i j : ℕ) :
    emit x i j = bitEncode ((block (kind E i j)).map (place i j)) := by
  simp only [emit, kind, anyF_joinsRaw h, BinaryNatEncoding.bitEncode_nat, decode_encodeNat,
    decide_eq_true_eq]
  split_ifs <;> rfl

private theorem polyEmit {n : List Bool → ℕ} {E : List Bool → List Bool} (hn : PolyCount n)
    (hE : IsPolyTime E) : IsPolyTime fun x =>
      (List.range (n x)).flatMap fun i => (List.range (n x)).flatMap (emit (E x) i) := by
  refine polyFlatMapRange hn (polyFlatMapRange (n := fun s => n (afterFrame s))
    (f := fun s j => emit (E (afterFrame s)) (firstFrame s).length j) (polyAfterFrame.comp hn) ?_)
  have hj := PolyCount.length polyFirstFrame
  have hi := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  exact polyIte (hi.eq hj) (polyBlock _ hi hj) (polyIte
    (polyAnyF isPolyTime_joinsRaw (polyPack hi.binary hj.binary)
      ((polyAfterFrame.comp polyAfterFrame).comp hE)) (polyBlock _ hi hj) (polyBlock _ hi hj))

/-- The reduction from SAT to 3-TRP. The puzzle has at least as many rows as the graph has
vertices. -/
private def reduce (x : List Bool) : List Bool :=
  let y := reduceCol x
  let n := (y ++ y ++ y).length
  (List.range n).flatMap fun i => (List.range n).flatMap
    (emit (firstFrame (afterFrame (convF y))) i)

private theorem polyReduce : IsPolyTime reduce :=
  have hy := isPolyTime_reduceCol
  polyEmit (PolyCount.length (polyAppend (polyAppend hy hy) hy))
    (((hy.comp isPolyTime_convF).comp polyAfterFrame).comp polyFirstFrame)

private theorem reduce_correct (x : List Bool) :
    Cslib.CookLevin.satDec x = threeColorDec (reduce x) := by
  obtain ⟨n, es, hx, hes⟩ := reduceCol_range x
  have hes' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hes e he).1, (hes e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => have h := (gad_good n es n le_rfl hes').2 e he; ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  let y := encodeE n es
  have hlen : n + 3 * es.length ≤ (y ++ y ++ y).length := by
    have : es.length ≤ (es.flatMap fun e => List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ [false])).length := by
      rw [List.length_flatMap, ← List.length_map]
      refine List.length_le_sum_of_one_le _ fun k hk => ?_
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hk
      simp [Nat.add_assoc]
      omega
    simp only [y, encodeE, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hd : bitDecode (firstFrame (afterFrame (convF y))) = some (gad n es) := by
    rw [show y = encodeE n es from rfl, convF_encodeE]
    change bitDecode (firstFrame (afterFrame (delimit _ ++ (delimit (bitEncode (gad n es)) ++ _))))
      = _
    rw [afterFrame_delimit, firstFrame_delimit, bitDecode_bitEncode]
  have hr : reduce x = bitEncode (puzzle (y ++ y ++ y).length (kind (gad n es))) := by
    simp only [reduce, hx, puzzle, PolyRaw.encode_flatMap, ← emit_eq hd]
    rfl
  rw [satDec_eq_col3Dec_reduceCol, hx, hr, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [threeColorDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [feasible_iff_colProper fun e he => ⟨(hg e he).1.trans_le hlen, (hg e he).2.1.trans_le hlen,
    (hg e he).2.2⟩, ← colorable_iff_exists_colProper hg, ← colorable_target_iff hes]
  exact ⟨fun h => ⟨wellFormedThree_puzzle _ _, h.2⟩, fun h => ⟨hes', h.2⟩⟩

/-- **SAT reduces to The three-color Tantrix rotation puzzle (3-TRP).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Baumeister and Rothe (2009). -/
public theorem satDec_polyManyOneRed_threeColor :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorDec :=
  ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzleThreeTwoColors
