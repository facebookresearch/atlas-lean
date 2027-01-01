/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KurottoMemNP

import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to KUROTTO

Reduce from EXACT COVER BY 3-SETS. Each column of tiles carries the selection bit of
one candidate set. Each row carries the number of selected sets containing one element,
starting at zero and ending at one. The only cells without circles have even parity,
so a numbered circle counts just its black neighbors.

The crossing uses a central 1 surrounded by four possible black cells. Their four
positions encode the four pairs of incoming bits. Each diagonal 1 sees two of these
positions and one wire end. Opposite ends are therefore complementary. An extra wire
on incidence tiles adds the column bit into the row, disallowing overflow.

## References

C. Iwamoto and T. Ibusuki, *Polynomial-time reductions from 3SAT to Kurotto and Juosan
puzzles*, IEICE Transactions on Information and Systems E103-D(3) (2020), 500–505,
doi:10.1587/transinf.2019FCP0004, Theorem 1 (not read; unverified).
The construction here is independent.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kurotto

open Cslib.Complexity.PolynomialEncoding BitstringEncoding ComplexityTheory
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible)

private abbrev Paint := ℕ → ℕ → Bool

private def total (f : Paint) (i j : ℕ) : ℕ :=
  (f (i - 1) j).toNat + (f (i + 1) j).toNat + (f i (j - 1)).toNat + (f i (j + 1)).toNat

-- A tile owns its north and west ports (0,4) and (6,0). Its south and east ports
-- (16,4) and (6,16) are the next tiles' north and west ports.
private def hole (add : Bool) : Paint
  | 0, 4 | 2, 4 | 4, 4 | 8, 6 | 10, 6 | 10, 4 | 12, 4 | 14, 4 => true
  | 6, 0 | 6, 2 | 7, 3 | 5, 7 | 5, 9 | 5, 11 | 5, 13 | 5, 15 => true
  | 5, 5 | 6, 4 | 6, 6 | 7, 5 | 10, 8 | 10, 10 | 8, 10 => true
  | 6, 10 => add
  | _, _ => false

private def fixed : List (ℕ × ℕ) :=
  [(1, 4), (3, 4), (6, 1), (7, 2),
   (5, 4), (5, 6), (6, 5), (7, 4), (7, 6),
   (9, 6), (10, 5), (11, 4), (13, 4), (15, 4),
   (10, 7), (10, 9), (9, 10), (5, 8), (5, 10), (5, 12), (5, 14), (6, 15)]

private def clues (add left right : Bool) :=
  fixed ++ (if add then [(7, 10)] else []) ++
    (if left then [(5, 2)] else []) ++ (if right then [(4, 13)] else [])

private def mask (add : Bool) (f : Paint) : Paint := fun i j =>
  hole add (i % 16) (j % 16) && f i j

private def Tile (add left right : Bool) (f : Paint) : Prop :=
  ∀ p ∈ clues add left right, total (mask add f) p.1 p.2 = 1

private theorem tile_sound {a l r : Bool} {f : Paint} (h : Tile a l r f) :
    f 16 4 = f 0 4 ∧
    (f 6 16).toNat = (f 6 0).toNat + (if a then (f 0 4).toNat else 0) ∧
    (l → f 6 0 = false) ∧ (r → f 6 16 = true) := by
  simp only [Tile, clues, List.forall_mem_append] at h
  obtain ⟨⟨⟨ht, ha⟩, hl⟩, hr⟩ := h
  have left : l → total (mask a f) 5 2 = 1 := fun e => hl (5, 2) (by simp [e])
  have right : r → total (mask a f) 4 13 = 1 := fun e => hr (4, 13) (by simp [e])
  clear hl hr
  have eq : ∀ b c : Bool, b = c ↔ b.toNat = c.toNat := by decide
  rw [eq (f 16 4), eq (f 6 0), eq (f 6 16) true]
  simp only [fixed, List.forall_mem_cons] at ht
  cases a <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.forall_mem_cons,
      total, mask, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMod, hole, Bool.false_and,
      Bool.true_and, Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_zero]
      at ht ha left right ⊢ <;>
    refine ⟨by omega, by omega, fun e => ?_, fun e => ?_⟩
  all_goals first | have := left e; omega | have := right e; omega

-- Values on the wires and at the four positions of the central switch.
private def fill (x y z : Bool) : Paint
  | 0, 4 | 4, 4 | 10, 6 | 12, 4 | 16, 4 | 10, 10 | 6, 10 => x
  | 2, 4 | 8, 6 | 10, 4 | 14, 4 | 10, 8 | 8, 10 => !x
  | 6, 0 | 7, 3 | 5, 9 => y
  | 6, 2 | 5, 7 => !y
  | 5, 13 | 6, 16 => z
  | 5, 11 | 5, 15 => !z
  | 5, 5 => !x && y
  | 6, 4 => !x && !y
  | 6, 6 => x && y
  | 7, 5 => x && !y
  | _, _ => false

private theorem tile_complete (a l r x y z : Bool)
    (hz : z.toNat = y.toNat + (if a then x.toNat else 0))
    (hl : l → y = false) (hr : r → z = true) : Tile a l r (fill x y z) := by
  revert hz hl hr
  unfold Tile
  revert a l r x y z
  decide +kernel

private theorem clue_bounds : ∀ a l r : Bool, ∀ p ∈ clues a l r,
    0 < p.1 ∧ p.1 < 16 ∧ 0 < p.2 ∧ p.2 < 16 ∧ (p.1 + p.2) % 2 = 1 := by
  decide +kernel

private theorem hole_even : ∀ a : Bool, ∀ i j : Fin 16,
    hole a i j → (i.val + j.val) % 2 = 0 := by
  decide +kernel

private def patch (f : Paint) (i j : ℕ) : Paint := fun u v => f (16 * i + u) (16 * j + v)

private def Tiling (n m : ℕ) (inc f : Paint) : Prop :=
  ∀ i < n, ∀ j < m, Tile (inc i j) (decide (j = 0)) (decide (j + 1 = m)) (patch f i j)

private def count (inc : Paint) (x : ℕ → Bool) (i j : ℕ) :=
  ∑ k ∈ Finset.range j, if inc i k then (x k).toNat else 0

private def Covers (n m : ℕ) (inc : Paint) : Prop :=
  ∃ x : ℕ → Bool, ∀ i < n, count inc x i m = 1

private theorem tiling_sound {n m : ℕ} {inc f : Paint} (hm : 0 < n → 0 < m)
    (h : Tiling n m inc f) : Covers n m inc := by
  let x (j : ℕ) := f 0 (16 * j + 4)
  let y (i j : ℕ) := f (16 * i + 6) (16 * j)
  refine ⟨x, fun i hi => ?_⟩
  have step (k : ℕ) (hk : k < n) (j : ℕ) (hj : j < m) :
      f (16 * (k + 1)) (16 * j + 4) = f (16 * k) (16 * j + 4) ∧
      (y k (j + 1)).toNat = (y k j).toNat +
        (if inc k j then (f (16 * k) (16 * j + 4)).toNat else 0) ∧
      (j = 0 → y k j = false) ∧ (j + 1 = m → y k (j + 1) = true) := by
    simpa only [patch, y, Nat.add_zero, Nat.mul_add, Nat.mul_one, decide_eq_true_eq] using
      tile_sound (h k hk j hj)
  have vertical (j : ℕ) (hj : j < m) : f (16 * i) (16 * j + 4) = x j := by
    induction i with
    | zero => rfl
    | succ i ih => exact (step i (by omega) j hj).1.trans (ih (by omega))
  have pos := hm (by omega)
  have across (j : ℕ) (hj : j ≤ m) : count inc x i j = (y i j).toNat := by
    induction j with
    | zero => simp [count, (step i hi 0 pos).2.2.1 rfl]
    | succ j ih =>
      have hj' : j < m := hj
      rw [(step i hi j hj').2.1, vertical j hj', ← ih (by omega)]
      exact Finset.sum_range_succ _ _
  have last := (step i hi (m - 1) (by omega)).2.2.2 (by omega)
  rw [Nat.sub_add_cancel pos] at last
  rw [across m le_rfl, last, Bool.toNat_true]

private theorem tile_congr {a l r : Bool} {f g : Paint} (hf : Tile a l r f)
    (he : ∀ u ≤ 16, ∀ v ≤ 16, mask a f u v = mask a g u v) : Tile a l r g := by
  intro p hp
  have hb := clue_bounds a l r p hp
  have ht := hf p hp
  unfold total at ht ⊢
  rw [he _ (by omega) _ (by omega), he _ (by omega) _ (by omega),
    he _ (by omega) _ (by omega), he _ (by omega) _ (by omega)] at ht
  exact ht

-- The boundary of a tile is read through the neighboring tile's coordinates. Only
-- the two ports are holes on the bottom and right edges.
private theorem tiling_complete {n m : ℕ} {inc : Paint} (h : Covers n m inc) :
    ∃ f, Tiling n m inc f := by
  obtain ⟨x, hx⟩ := h
  let y (i j : ℕ) := decide (count inc x i j = 1)
  let f : Paint := fun u v =>
    fill (x (v / 16)) (y (u / 16) (v / 16)) (y (u / 16) (v / 16 + 1)) (u % 16) (v % 16)
  refine ⟨f, fun i hi j hj => ?_⟩
  have bit (k : ℕ) (hk : k ≤ m) : (y i k).toNat = count inc x i k := by
    have bound : count inc x i k ≤ count inc x i m :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    rw [hx i hi] at bound
    unfold y
    rcases show count inc x i k = 0 ∨ count inc x i k = 1 by omega with e | e <;> simp [e]
  have hz : (y i (j + 1)).toNat = (y i j).toNat + (if inc i j then (x j).toNat else 0) := by
    rw [bit _ hj, bit _ (by omega)]
    exact Finset.sum_range_succ _ _
  have ht := tile_complete (inc i j) (decide (j = 0)) (decide (j + 1 = m))
    (x j) (y i j) (y i (j + 1)) hz
    (by intro e; simp [y, count, of_decide_eq_true e])
    (by intro e; simp [y, of_decide_eq_true e, hx i hi])
  apply tile_congr ht
  intro u hu v hv
  by_cases h₁ : u = 16
  · subst u
    by_cases h₂ : v = 4
    · subst v
      simp only [mask, patch, f, show (16 * j + 4) / 16 = j by omega,
        show (16 * j + 4) % 16 = 4 by omega, show (16 * i + 16) % 16 = 0 by omega, fill]
    · have : hole (inc i j) (16 % 16) (v % 16) = false := by
        simp [hole, show v % 16 ≠ 4 by omega]
      simp [mask, this]
  by_cases h₂ : v = 16
  · subst v
    by_cases h₃ : u = 6
    · subst u
      simp only [mask, patch, f, show (16 * i + 6) / 16 = i by omega,
        show (16 * i + 6) % 16 = 6 by omega, show (16 * j + 16) % 16 = 0 by omega,
        show (16 * j + 16) / 16 = j + 1 by omega, fill]
    · have : hole (inc i j) (u % 16) (16 % 16) = false := by
        simp [hole, show u % 16 ≠ 6 by omega]
      simp [mask, this]
  simp only [mask, patch, f, show (16 * i + u) / 16 = i by omega,
    show (16 * j + v) / 16 = j by omega, show (16 * i + u) % 16 = u by omega,
    show (16 * j + v) % 16 = v by omega]

-- On the checkerboard of holes every black component is a singleton.
private theorem count_neighbors {I : KurottoInstance} (B : Set (Cell I)) (f : Paint)
    (hb : ∀ p : Cell I, p ∈ B ↔ f p.1 p.2 = true)
    (he : ∀ p ∈ B, (p.1.val + p.2.val) % 2 = 0) (p : Cell I)
    (hu : 0 < p.1.val) (hd : p.1.val + 1 < rows I)
    (hl : 0 < p.2.val) (hr : p.2.val + 1 < cols I) :
    (extending I B p).ncard = total f p.1 p.2 := by
  classical
  let u : Cell I := (⟨p.1.val - 1, by omega⟩, p.2)
  let d : Cell I := (⟨p.1.val + 1, hd⟩, p.2)
  let l : Cell I := (p.1, ⟨p.2.val - 1, by omega⟩)
  let r : Cell I := (p.1, ⟨p.2.val + 1, hr⟩)
  let s : Finset (Cell I) := {u, d, l, r}
  have adj (q : Cell I) : (grid (rows I) (cols I)).Adj p q ↔ q ∈ s := by
    simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, s, Finset.mem_insert,
      Finset.mem_singleton, u, d, l, r, Prod.ext_iff, Fin.ext_iff]
    omega
  have ext : extending I B p = ↑(s.filter (· ∈ B)) := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_filter, ← adj]
    constructor
    · rintro ⟨hq, t, ht, hbt, path⟩
      refine ⟨?_, hq⟩
      rcases (SimpleGraph.reachable_iff_reflTransGen _ _ |>.mp path).cases_tail with h | ⟨w, _, hw⟩
      · exact (show q = t from congrArg Subtype.val h) ▸ ht
      · have hw' := he w w.property
        have hq' := he q hq
        simp only [SimpleGraph.induce_adj, grid, SimpleGraph.boxProd_adj,
          SimpleGraph.pathGraph_adj, Fin.ext_iff] at hw
        omega
    · exact fun h => ⟨h.2, q, h.1, h.2, .refl _⟩
  rw [ext, Set.ncard_coe_finset, Finset.card_filter]
  unfold s
  rw [Finset.sum_insert (by simp [u, d, l, r, Fin.ext_iff]; omega),
    Finset.sum_insert (by simp [d, l, r, Fin.ext_iff]),
    Finset.sum_insert (by simp [l, r, Fin.ext_iff]), Finset.sum_singleton]
  simp [hb, Bool.toNat, total, add_assoc, u, d, l, r]

private def openAt (inc : Paint) : Paint := fun u v =>
  hole (inc (u / 16) (v / 16)) (u % 16) (v % 16)

private def marked (n m : ℕ) (inc : Paint) : Paint := fun u v =>
  decide (u / 16 < n ∧ v / 16 < m ∧ (u % 16, v % 16) ∈
    clues (inc (u / 16) (v / 16)) (decide (v / 16 = 0)) (decide (v / 16 + 1 = m)))

private def shade (inc f : Paint) : Paint := fun u v => openAt inc u v && f u v

private theorem open_even {inc : Paint} {u v : ℕ} (h : openAt inc u v) : (u + v) % 2 = 0 := by
  have := hole_even (inc (u / 16) (v / 16)) ⟨u % 16, by omega⟩ ⟨v % 16, by omega⟩ h
  dsimp only at this
  omega

private theorem marked_bounds {n m u v : ℕ} {inc : Paint} (h : marked n m inc u v) :
    0 < u ∧ u < 16 * n ∧ 0 < v ∧ v < 16 * m ∧ openAt inc u v = false := by
  obtain ⟨hi, hj, hp⟩ := of_decide_eq_true h
  have hb := clue_bounds _ _ _ _ hp
  dsimp only at hb
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  by_contra! ho
  have := open_even (show openAt inc u v = true by simpa using ho)
  omega

private theorem total_patch (inc f : Paint) (i j u v : ℕ)
    (hu : 0 < u) (hu' : u < 16) (hv : 0 < v) (hv' : v < 16) :
    total (shade inc f) (16 * i + u) (16 * j + v) =
      total (mask (inc i j) (patch f i j)) u v := by
  have loc (s t : ℕ) (hs : s ≤ 16) (ht : t ≤ 16) :
      shade inc f (16 * i + s) (16 * j + t) = mask (inc i j) (patch f i j) s t := by
    simp only [shade, openAt, mask, patch, show (16 * i + s) % 16 = s % 16 by omega,
      show (16 * j + t) % 16 = t % 16 by omega]
    by_cases hs' : s = 16
    · subst s
      by_cases h : t % 16 = 4 <;> simp [h, hole]
    by_cases ht' : t = 16
    · subst t
      by_cases h : s % 16 = 6 <;> simp [h, hole]
    rw [show (16 * i + s) / 16 = i by omega, show (16 * j + t) / 16 = j by omega]
  unfold total
  rw [Nat.add_sub_assoc hu, Nat.add_sub_assoc hv, Nat.add_assoc (16 * i) u,
    Nat.add_assoc (16 * j) v, loc _ _ (by omega) (by omega), loc _ _ (by omega) (by omega),
    loc _ _ (by omega) (by omega), loc _ _ (by omega) (by omega)]

private theorem tiling_iff (n m : ℕ) (inc f : Paint) :
    Tiling n m inc f ↔ ∀ u v, marked n m inc u v → total (shade inc f) u v = 1 := by
  constructor
  · intro h u v hm
    obtain ⟨hi, hj, hp⟩ := of_decide_eq_true hm
    obtain ⟨a, b, c, d, _⟩ := clue_bounds _ _ _ _ hp
    have e := total_patch inc f (u / 16) (v / 16) (u % 16) (v % 16) a b c d
    rw [Nat.div_add_mod, Nat.div_add_mod] at e
    exact e.trans (h _ hi _ hj _ hp)
  · rintro h i hi j hj ⟨u, v⟩ hp
    obtain ⟨a, b, c, d, _⟩ := clue_bounds _ _ _ _ hp
    dsimp only at a b c d ⊢
    rw [← total_patch inc f i j u v a b c d]
    apply h
    simp only [marked, decide_eq_true_eq, show (16 * i + u) / 16 = i by omega,
      show (16 * j + v) / 16 = j by omega, show (16 * i + u) % 16 = u by omega,
      show (16 * j + v) % 16 = v by omega]
    exact ⟨hi, hj, hp⟩

private def pixel (n m : ℕ) (inc : Paint) (u v : ℕ) :=
  (!openAt inc u v, marked n m inc u v, (marked n m inc u v).toNat)

-- The extra row and column hold the final ports, also when the incidence matrix is empty.
private def board (n m : ℕ) (inc : Paint) : KurottoInstance :=
  (List.range (16 * n + 1)).map fun u => (List.range (16 * m + 1)).map (pixel n m inc u)

private theorem height (n m : ℕ) (inc : Paint) : rows (board n m inc) = 16 * n + 1 := by
  simp [rows, board]

private theorem width (n m : ℕ) (inc : Paint) : cols (board n m inc) = 16 * m + 1 := by
  simp [cols, board, List.headD_eq_head?_getD, List.head?_eq_getElem?]

private theorem board_entry {n m : ℕ} {inc : Paint} (p : Cell (board n m inc)) :
    entry _ p = pixel n m inc p.1 p.2 := by
  have hu := p.1.isLt.trans_le (height n m inc).le
  have hv := p.2.isLt.trans_le (width n m inc).le
  simp [entry, board, List.getElem?_range hu, List.getElem?_range hv]

private theorem board_wf (n m : ℕ) (inc : Paint) : WellFormed (board n m inc) := by
  rw [WellFormed, height, width]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro row hrow
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hrow
    simp
  · intro row hrow e he
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    constructor
    · intro h
      simp [pixel, (marked_bounds (n := n) (m := m) (inc := inc) (u := u) (v := v) h).2.2.2.2]
    · intro h
      change marked n m inc u v = false at h
      simp [pixel, h]

private theorem solves_iff {n m : ℕ} {inc f : Paint} (B : Set (Cell (board n m inc)))
    (hb : ∀ p, p ∈ B ↔ shade inc f p.1 p.2 = true) :
    Solves (board n m inc) B ↔ Tiling n m inc f := by
  have ho (p) (hp : p ∈ B) : openAt inc p.1 p.2 := (Bool.and_eq_true _ _ |>.mp ((hb p).mp hp)).1
  have hcount (p : Cell (board n m inc)) (h : marked n m inc p.1 p.2) :
      (extending _ B p).ncard = total (shade inc f) p.1 p.2 := by
    obtain ⟨a, b, c, d, _⟩ := marked_bounds h
    exact count_neighbors B _ hb (fun q hq => open_even (ho q hq)) p a
      ((Nat.succ_lt_succ b).trans_le (height n m inc).ge) c
      ((Nat.succ_lt_succ d).trans_le (width n m inc).ge)
  rw [tiling_iff]
  constructor
  · intro h u v hm
    obtain ⟨_, b, _, d, he⟩ := marked_bounds hm
    let p : Cell (board n m inc) := (⟨u, by rw [height]; omega⟩, ⟨v, by rw [width]; omega⟩)
    have e : entry _ p = (true, true, 1) := by
      rw [board_entry]
      simp [p, pixel, hm, he]
    have := h.2 p (by rw [e]) (by rw [e])
    rw [hcount p hm, e] at this
    exact this
  · intro h
    refine ⟨fun p hp => by simp [board_entry, pixel, ho p hp], ?_⟩
    intro p _ hm
    rw [board_entry] at hm ⊢
    change marked n m inc p.1 p.2 = true at hm
    rw [hcount p hm, h _ _ hm]
    simp [pixel, hm]

private theorem board_iff {n m : ℕ} (inc : Paint) (hm : 0 < n → 0 < m) :
    KurottoFeasible (board n m inc) ↔ Covers n m inc := by
  classical
  constructor
  · rintro ⟨B, h⟩
    let f : Paint := fun u v => decide (∃ p ∈ B, p.1.val = u ∧ p.2.val = v)
    refine tiling_sound (f := f) hm ((solves_iff B ?_).mp h)
    intro p
    simp only [shade, f, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro hp
      have he : openAt inc p.1 p.2 := by simpa [board_entry, pixel] using h.1 p hp
      exact ⟨he, p, hp, rfl, rfl⟩
    · rintro ⟨_, q, hq, h₁, h₂⟩
      exact (show q = p from Prod.ext (Fin.ext h₁) (Fin.ext h₂)) ▸ hq
  · intro h
    obtain ⟨f, hf⟩ := tiling_complete h
    exact ⟨{p | shade inc f p.1 p.2}, (solves_iff _ (fun _ => Iff.rfl)).mpr hf⟩

private def incidence (C : List (List ℕ)) : Paint := fun i j => decide (i ∈ C.getD j [])

private theorem count_one (C : List (List ℕ)) (x : ℕ → Bool) (i : ℕ) :
    count (incidence C) x i C.length = 1 ↔
      ∃! j, j < C.length ∧ x j = true ∧ i ∈ C.getD j [] := by
  have e (k : ℕ) : (if incidence C i k then (x k).toNat else 0) =
      if x k = true ∧ i ∈ C.getD k [] then 1 else 0 := by
    cases h : x k <;> simp [incidence]
  simp only [count, e, ← Finset.card_filter, Finset.card_eq_one_iff_existsUnique,
    Finset.mem_filter, Finset.mem_range]

-- Uniqueness in the source concerns *sets as listed*, not indices. Select the first
-- occurrence of each chosen list, so repetitions do not increase a count.
private theorem covers_iff (q : ℕ) (C : List (List ℕ)) :
    Covers (3 * q) C.length (incidence C) ↔ ExactCoverBy3SetsFeasible (q, C) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    let sub := (C.zipIdx.filter fun p => x p.2).map Prod.fst
    have mem (s : List ℕ) : s ∈ sub ↔ ∃ j, j < C.length ∧ x j = true ∧ C.getD j [] = s := by
      simp only [sub, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?]
      constructor
      · rintro ⟨⟨t, j⟩, ⟨hj, he⟩, rfl⟩
        obtain ⟨hlt, ht⟩ := List.getElem?_eq_some_iff.mp hj
        exact ⟨j, hlt, he, (List.getD_eq_getElem C [] hlt).trans ht⟩
      · rintro ⟨j, hj, he, rfl⟩
        exact ⟨(C.getD j [], j), ⟨by simp [List.getElem?_eq_getElem hj], he⟩, rfl⟩
    refine ⟨sub, ?_, fun i hi => ?_⟩
    · change sub.Sublist C
      simpa [sub] using (List.filter_sublist (p := fun p => x p.2) (l := C.zipIdx)).map Prod.fst
    · obtain ⟨j, ⟨hj, he, hmem⟩, uniq⟩ := (count_one C x i).mp (hx i hi)
      refine ⟨C.getD j [], ⟨(mem _).mpr ⟨j, hj, he, rfl⟩, hmem⟩, ?_⟩
      rintro s ⟨hs, hsi⟩
      obtain ⟨k, hk, hek, rfl⟩ := (mem s).mp hs
      rw [uniq k ⟨hk, hek, hsi⟩]
  · rintro ⟨sub, hs, hu⟩
    let x (j : ℕ) := decide (∃ s ∈ sub, C.idxOf s = j)
    have get (s) (h : s ∈ sub) : C.getD (C.idxOf s) [] = s := by
      have ht := List.idxOf_lt_length_iff.mpr (hs.subset h)
      exact (List.getD_eq_getElem C [] ht).trans (List.getElem_idxOf ht)
    refine ⟨x, fun i hi => (count_one C x i).mpr ?_⟩
    obtain ⟨s, ⟨h, hsi⟩, uniq⟩ := hu i hi
    refine ⟨C.idxOf s, ⟨List.idxOf_lt_length_iff.mpr (hs.subset h),
      decide_eq_true ⟨s, h, rfl⟩, by rwa [get s h]⟩, ?_⟩
    rintro k ⟨_, hk, hki⟩
    obtain ⟨t, ht, rfl⟩ := of_decide_eq_true hk
    rw [get t ht] at hki
    rw [uniq t ⟨ht, hki⟩]

private def triple (n : ℕ) (s : List ℕ) : Bool :=
  let a := s.getD 0 0
  let b := s.getD 1 0
  let c := s.getD 2 0
  decide (s.length = 3 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a < n ∧ b < n ∧ c < n)

private theorem triple_iff (n : ℕ) (s : List ℕ) :
    triple n s ↔ s.length = 3 ∧ s.Nodup ∧ ∀ i ∈ s, i < n := by
  by_cases h : s.length = 3
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp h
    simp [triple, and_assoc]
  · simp [triple, h]

-- A feasible, well-formed input has q ≤ |C|. Test this before expanding the
-- binary universe size, and cap the size even on the unused branch.
private def valid (I : ExactCoverBy3SetsInstance) :=
  decide (I.1 ≤ I.2.length) && I.2.all (triple (3 * I.1))

private def size (I : ExactCoverBy3SetsInstance) := 3 * min I.1 I.2.length

private def convertCover (I : ExactCoverBy3SetsInstance) : KurottoInstance :=
  if valid I then board (size I) I.2.length (incidence I.2) else []

private theorem valid_iff (I : ExactCoverBy3SetsInstance) :
    valid I ↔ I.1 ≤ I.2.length ∧ ExactCoverBy3Sets.WellFormed I := by
  simp [valid, List.all_eq_true, triple_iff, ExactCoverBy3Sets.WellFormed]

private theorem correct (I : ExactCoverBy3SetsInstance) :
    (WellFormed (convertCover I) ∧ KurottoFeasible (convertCover I)) ↔
      ExactCoverBy3Sets.WellFormed I ∧ ExactCoverBy3SetsFeasible I := by
  rcases I with ⟨q, C⟩
  have eq (hv : valid (q, C)) : convertCover (q, C) = board (3 * q) C.length (incidence C) := by
    simp only [convertCover, hv, ↓reduceIte, size, min_eq_left ((valid_iff _).mp hv).1]
  by_cases hv : valid (q, C)
  · obtain ⟨hle, hw⟩ := (valid_iff _).mp hv
    change q ≤ C.length at hle
    rw [eq hv, board_iff _ (by omega), covers_iff, and_iff_right (board_wf ..), and_iff_right hw]
  · rw [convertCover, ite_eq_right hv]
    have no : ¬ WellFormed [] := by simp [WellFormed, rows]
    constructor
    · exact fun h => (no h.1).elim
    · rintro ⟨hw, sub, hs, hu⟩
      have hsub : List.range (3 * q) ⊆ C.flatten := by
        intro i hi
        obtain ⟨s, ⟨h, hmem⟩, _⟩ := hu i (List.mem_range.mp hi)
        exact List.mem_flatten.mpr ⟨s, hs.subset h, hmem⟩
      have hlen : C.flatten.length = 3 * C.length := by
        have h : ∀ s ∈ C, s.length = 3 := fun s h => (hw s h).1
        clear * - h
        induction C with
        | nil => rfl
        | cons s C ih =>
          rw [List.flatten_cons, List.length_append, h s (by simp),
            ih (fun t ht => h t (by simp [ht])), List.length_cons]
          omega
      have le := List.nodup_range.length_le_of_subset hsub
      rw [hlen, List.length_range] at le
      exact (hv ((valid_iff _).mpr ⟨show q ≤ C.length by omega, hw⟩)).elim

/-! ### Polynomial running time on the binary encoding -/

open FrameLoop

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawTriple : PolyRaw (fun z : ℕ × List ℕ => triple z.1 z.2) := by
  have el (i : ℕ) : PolyRaw (fun z : ℕ × List ℕ => z.2.getD i 0) :=
    PolyRaw.getD_comp PolyRaw.snd (PolyRaw.const i) 0
  have ne (i j : ℕ) : PolyRaw (fun z : ℕ × List ℕ => decide (z.2.getD i 0 ≠ z.2.getD j 0)) := by
    simpa only [ne_eq, decide_not] using PolyRaw.boolOp (fun b _ => !b)
      (((el i).pair (el j)).comp PolyRaw.natEq) (PolyRaw.const false)
  have lt (i : ℕ) := ((el i).pair PolyRaw.fst).comp PolyRaw.natLt
  simp only [triple, Bool.decide_and]
  exact PolyRaw.boolOp Bool.and
    (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
    (PolyRaw.boolOp Bool.and (ne 0 1) (PolyRaw.boolOp Bool.and (ne 0 2)
      (PolyRaw.boolOp Bool.and (ne 1 2) (PolyRaw.boolOp Bool.and (lt 0)
        (PolyRaw.boolOp Bool.and (lt 1) (lt 2))))))

private theorem rawFlag {p : α → Bool} (hp : PolyRaw p) (g : Bool → α → β)
    (h : ∀ b, PolyRaw (g b)) : PolyRaw (fun x => g (p x) x) := by
  refine (hp.ite (h true) (h false)).congr fun x => ?_
  cases p x <;> rfl

-- A fixed finite table costs two lookups, independently of its contents.
private theorem rawTable {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) (g : ℕ → ℕ → β) :
    PolyRaw (fun x => g (u x % 16) (v x % 16)) := by
  let t := (List.range 16).map fun i => (List.range 16).map (g i)
  have mod16 {w : α → ℕ} (hw : PolyRaw w) : PolyRaw (fun x => w x % 16) :=
    (hw.pair (PolyRaw.const 16)).comp BinaryNatArith.natMod_raw
  have row := PolyRaw.getD_comp (PolyRaw.const t) (mod16 hu) []
  refine (row.getD_comp (mod16 hv) (g 0 0)).congr fun x => ?_
  simp [t, List.getElem?_range (show u x % 16 < 16 by omega),
    List.getElem?_range (show v x % 16 < 16 by omega)]

private theorem rawPixel {n m u v : α → ℕ} {C : α → List (List ℕ)}
    (hn : PolyRaw n) (hm : PolyRaw m) (hC : PolyRaw C) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => pixel (n x) (m x) (incidence (C x)) (u x) (v x)) := by
  have row := hu.natDiv (PolyRaw.const 16)
  have col := hv.natDiv (PolyRaw.const 16)
  have add := PolyRaw.decide_mem row (hC.getD_comp col [])
  have left := (col.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have right := ((col.comp PolyRaw.succ).pair hm).comp PolyRaw.natEq
  have active := PolyRaw.boolOp Bool.and ((row.pair hn).comp PolyRaw.natLt)
    ((col.pair hm).comp PolyRaw.natLt)
  let stamp (a l r b : Bool) (i j : ℕ) :=
    let num := b && decide ((i, j) ∈ clues a l r)
    (!hole a i j, num, num.toNat)
  have h : PolyRaw (fun x => stamp (incidence (C x) (u x / 16) (v x / 16))
      (decide (v x / 16 = 0)) (decide (v x / 16 + 1 = m x))
      (decide (u x / 16 < n x) && decide (v x / 16 < m x)) (u x % 16) (v x % 16)) := by
    refine rawFlag add (fun a x => stamp a (decide (v x / 16 = 0))
      (decide (v x / 16 + 1 = m x)) (decide (u x / 16 < n x) && decide (v x / 16 < m x))
      (u x % 16) (v x % 16)) fun a => ?_
    refine rawFlag left (fun l x => stamp a l (decide (v x / 16 + 1 = m x))
      (decide (u x / 16 < n x) && decide (v x / 16 < m x)) (u x % 16) (v x % 16)) fun l => ?_
    refine rawFlag right (fun r x => stamp a l r
      (decide (u x / 16 < n x) && decide (v x / 16 < m x)) (u x % 16) (v x % 16)) fun r => ?_
    exact rawFlag active (fun b x => stamp a l r b (u x % 16) (v x % 16))
      (fun b => rawTable hu hv (stamp a l r b))
  exact h.congr fun x => by
    simp only [pixel, stamp, openAt, marked, Bool.decide_and, Bool.and_assoc]

end

private theorem rawConvert : PolyRaw convertCover := by
  have q : PolyRaw (fun I : ExactCoverBy3SetsInstance => I.1) := PolyRaw.fst
  have m : PolyRaw (fun I : ExactCoverBy3SetsInstance => I.2.length) :=
    PolyRaw.snd.comp PolyRaw.length
  have le : PolyRaw (fun I : ExactCoverBy3SetsInstance => decide (I.1 ≤ I.2.length)) := by
    simpa only [not_lt, ← decide_not] using
      PolyRaw.boolOp (fun b _ => !b) ((m.pair q).comp PolyRaw.natLt) (PolyRaw.const false)
  have hv : PolyRaw valid := PolyRaw.boolOp Bool.and le
    (PolyRaw.all_comp (p := fun I => triple (3 * I.1)) PolyRaw.snd
      (((PolyRaw.fst.comp ((PolyRaw.const 3).natMul q)).pair PolyRaw.snd).comp rawTriple))
  have n : PolyRaw size := (PolyRaw.const 3).natMul ((le.ite q m).congr fun I => by
    simp [min_def])
  have bound (I : ExactCoverBy3SetsInstance) : I.2.length ≤ (bitEncode I).length := by
    rw [PolyRaw.encode_prod, List.length_append]
    exact (PolyRaw.length_le_encode_list I.2).trans (Nat.le_add_left ..)
  have axis {d : ExactCoverBy3SetsInstance → ℕ} (hd : PolyRaw d)
      (h : ∀ I, d I ≤ 3 * I.2.length) : PolyRaw (fun I => List.range (16 * d I + 1)) := by
    apply (((PolyRaw.const 16).natMul hd).natAdd (PolyRaw.const 1)).range
      (Polynomial.C 48 * Polynomial.X + 1)
    intro I
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    have := h I
    have := bound I
    omega
  have rows' := axis n (by intro I; unfold size; omega)
  have cols' := axis m (by intro I; omega)
  refine hv.ite ?_ PolyRaw.nil
  unfold board
  refine PolyRaw.listMap (f := fun I u =>
    (List.range (16 * I.2.length + 1)).map (pixel (size I) I.2.length (incidence I.2) u)) rows' ?_
  refine PolyRaw.listMap (f := fun p =>
    pixel (size p.1) p.1.2.length (incidence p.1.2) p.2) (PolyRaw.fst.comp cols') ?_
  have input : PolyRaw (fun x : (ExactCoverBy3SetsInstance × ℕ) × ℕ => x.1.1) :=
    PolyRaw.fst.comp PolyRaw.fst
  exact rawPixel (input.comp n) (input.comp m) (input.comp PolyRaw.snd)
    (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd

private theorem reduction : Cslib.Complexity.PolyManyOneRed
    ExactCoverBy3Sets.exactCoverBy3SetsDec kurottoDec := by
  classical
  have h := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    rawConvert []
  refine ⟨_, h.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff, Function.comp_apply]
  unfold ExactCoverBy3Sets.exactCoverBy3SetsDec kurottoDec
  rw [bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [WellFormed, rows]
  | some I =>
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact (correct I).symm

/-- **SAT reduces to KUROTTO.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Iwamoto and Ibusuki (2020), Theorem 1. -/
public theorem satDec_polyManyOneRed_kurotto :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kurottoDec :=
  ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets.trans reduction

end MetaMathlibExt.Complexity.NPComplete.Kurotto
