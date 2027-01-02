/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TilepaintDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.IntervalCases

/-!
# SAT reduces to TILEPAINT

This module proves `satDec_polyManyOneRed_tilepaint`: SAT has a polynomial-time many-one reduction
to TILEPAINT. The map is the repository's reduction of SAT to 3-COLOR
(`Cslib.Complexity.Karp.reduceCol`), followed by a reduction of 3-COLOR to TILEPAINT derived here.

For the underlying NP-hardness result:
C. Iwamoto and T. Ide, "Five Cells and Tilepaint are NP-complete", IEICE Transactions on
Information and Systems E105-D(3) (2022), 508-516, doi:10.1587/transinf.2021FCP0001,
Theorem 1.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tilepaint

/-! ### The instance -/

-- A graph on the vertices below `n` whose edges are numbered by some of the `r < n`: when `edge r`
-- holds, edge `r` joins `fst r` and `snd r`.
private structure Graph where
  n : ℕ
  edge : ℕ → Bool
  fst : ℕ → ℕ
  snd : ℕ → ℕ

namespace Graph

variable (G : Graph)

-- The grid has three bands of `n` rows, one for each color, and `6 * n` blocks of three columns.
-- Block `3 * v` stands for vertex `v` and block `3 * (n + r)` for edge `r`; the other blocks are
-- padding. Row `r` of each band is linked to the blocks of edge `r` and of its two ends.
private def link (r i : ℕ) : Bool :=
  G.edge r && (decide (i = 3 * G.fst r) || decide (i = 3 * G.snd r) || decide (i = 3 * (G.n + r)))

-- In row `r` of each band, the first cell of every block is live, and so is the second cell of the
-- blocks linked to the row.
private def live (r c : ℕ) : Bool :=
  decide (c % 3 = 0) || (decide (c % 3 = 1) && G.link r (c / 3))

-- The live cells of block `i` in band `k` form the tile `4 * i + k`, and its other cells form the
-- tile `4 * i + 3`.
private def name (r c : ℕ) : ℕ := 4 * (c / 3) + if G.live (r % G.n) c then r / G.n else 3

-- The numbers of the rows and of the columns.
private def rowSum (r : ℕ) : ℕ := 2 * G.n + if G.edge (r % G.n) then 1 else 0

private def colSum (c : ℕ) : ℕ := Nat.count (fun r => G.live r c) G.n

private def inst : TilepaintInstance :=
  ((List.range (3 * G.n)).map fun r => (List.range (18 * G.n)).map (G.name r),
    (List.range (3 * G.n)).map G.rowSum, (List.range (18 * G.n)).map G.colSum)

private theorem rows_inst : rows G.inst = 3 * G.n := by simp [inst, rows]

variable {G}

private theorem cols_inst (h : 0 < G.n) : cols G.inst = 18 * G.n := by
  simp [inst, cols, List.headD_eq_head?_getD, List.head?_range, h.ne']

private theorem row_lt (r : Fin (rows G.inst)) : r.val < 3 * G.n := G.rows_inst ▸ r.isLt

private theorem col_lt (h : 0 < G.n) (c : Fin (cols G.inst)) : c.val < 18 * G.n :=
  cols_inst h ▸ c.isLt

private theorem tile_inst (h : 0 < G.n) (p : Fin (rows G.inst) × Fin (cols G.inst)) :
    tile G.inst p = G.name p.1 p.2 := by
  simp [tile, inst, List.getD, row_lt p.1, col_lt h p.2]

private theorem band (h : 0 < G.n) {r : ℕ} (hr : r < 3 * G.n) :
    ∃ k < 3, ∃ s < G.n, r = k * G.n + s :=
  ⟨r / G.n, Nat.div_lt_of_lt_mul (by omega), r % G.n, Nat.mod_lt _ h, (Nat.div_add_mod' _ _).symm⟩

private theorem band_lt {k s : ℕ} (hk : k < 3) (hs : s < G.n) : k * G.n + s < 3 * G.n := by
  have := Nat.mul_le_mul_right G.n (show k ≤ 2 by omega)
  omega

private theorem name_band {k s : ℕ} (hs : s < G.n) (c : ℕ) :
    G.name (k * G.n + s) c = 4 * (c / 3) + if G.live s c then k else 3 := by
  rw [name, Nat.mul_add_mod_of_lt hs, Nat.mul_comm k, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hs, Nat.add_zero]

private theorem name_zero {k s : ℕ} (hs : s < G.n) (i : ℕ) :
    G.name (k * G.n + s) (3 * i) = 4 * i + k := by
  simp [name_band hs, live]

private theorem name_one {k s : ℕ} (hs : s < G.n) (i : ℕ) :
    G.name (k * G.n + s) (3 * i + 1) = 4 * i + if G.link s i then k else 3 := by
  simp [name_band hs, live, Nat.mul_add_div]

private theorem name_two (r i : ℕ) : G.name r (3 * i + 2) = 4 * i + 3 := by
  simp [name, live, Nat.mul_add_div]

/-! ### Tiles are connected -/

-- The cells `(r, c)` and `(s, d)` are connected through adjacent cells of the same tile.
private def Joined (G : Graph) (r c s d : ℕ) : Prop :=
  ∃ (hr : r < rows G.inst) (hc : c < cols G.inst) (hs : s < rows G.inst) (hd : d < cols G.inst),
    (tileGraph G.inst).Reachable (⟨r, hr⟩, ⟨c, hc⟩) (⟨s, hs⟩, ⟨d, hd⟩)

private theorem Joined.trans {r c s d t e : ℕ} (h : Joined G r c s d) (h' : Joined G s d t e) :
    Joined G r c t e := by
  obtain ⟨hr, hc, _, _, h⟩ := h
  obtain ⟨_, _, ht, he, h'⟩ := h'
  exact ⟨hr, hc, ht, he, h.trans h'⟩

private theorem Joined.symm {r c s d : ℕ} (h : Joined G r c s d) : Joined G s d r c := by
  obtain ⟨hr, hc, hs, hd, h⟩ := h
  exact ⟨hs, hd, hr, hc, SimpleGraph.Reachable.symm h⟩

private theorem joined_step (h : 0 < G.n) {r c s d : ℕ} (hs : s < 3 * G.n) (hd : d < 18 * G.n)
    (ha : r + 1 = s ∧ c = d ∨ c + 1 = d ∧ r = s) (hn : G.name r c = G.name s d) :
    Joined G r c s d := by
  refine ⟨by rw [rows_inst]; omega, by rw [cols_inst h]; omega, by rwa [rows_inst],
    by rwa [cols_inst h], SimpleGraph.Adj.reachable ?_⟩
  simp only [tileGraph, grid, SimpleGraph.inf_adj, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, SimpleGraph.fromRel_adj, tile_inst h, hn, Fin.ext_iff, ne_eq,
    Prod.mk.injEq, or_self, and_true]
  omega

-- A vertical strip of one tile.
private theorem joined_down (h : 0 < G.n) {a c : ℕ} (hc : c < 18 * G.n) (m : ℕ)
    (ha : a + m < 3 * G.n) (hn : ∀ j ≤ m, G.name (a + j) c = G.name a c) :
    Joined G a c (a + m) c := by
  induction m with
  | zero => exact ⟨by rwa [rows_inst], by rwa [cols_inst h], by rwa [rows_inst],
      by rwa [cols_inst h], .refl _⟩
  | succ m ih =>
    exact (ih (by omega) fun j hj => hn j (by omega)).trans (joined_step h ha hc
      (Or.inl ⟨rfl, rfl⟩) ((hn m (by omega)).trans (hn (m + 1) le_rfl).symm))

-- Every cell of a tile is joined to the topmost cell of the tile in the first or third column of
-- its block.
private theorem joined_root (h : 0 < G.n) (t : ℕ) : ∃ a d, ∀ r < 3 * G.n, ∀ c < 18 * G.n,
    G.name r c = t → Joined G a d r c := by
  obtain ⟨i, m, hm, rfl⟩ : ∃ i m, m < 4 ∧ t = 4 * i + m := ⟨t / 4, t % 4, by omega, by omega⟩
  refine ⟨if m = 3 then 0 else m * G.n, if m = 3 then 3 * i + 2 else 3 * i,
    fun r hr c hc ht => ?_⟩
  obtain ⟨k, hk, s, hs, rfl⟩ := band h hr
  obtain ⟨j, b, hb, rfl⟩ : ∃ j b, b < 3 ∧ c = 3 * j + b := ⟨c / 3, c % 3, by omega, by omega⟩
  have top := joined_down h (a := k * G.n) (c := 3 * j) (by omega) s hr fun x hx => by
    rw [name_zero (by omega), ← Nat.add_zero (k * G.n), name_zero h]
  have dead := joined_down h (a := 0) (c := 3 * j + 2) (by omega) (k * G.n + s) (by omega)
    fun x hx => by rw [name_two, name_two]
  rw [Nat.zero_add] at dead
  obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  · rw [Nat.add_zero, name_zero hs] at ht
    obtain ⟨rfl, rfl⟩ : j = i ∧ k = m := by omega
    simpa [hk.ne] using top
  · rw [name_one hs] at ht
    cases hl : G.link s j with
    | true =>
      simp only [hl, ite_true] at ht
      obtain ⟨rfl, rfl⟩ : j = i ∧ k = m := by omega
      have := top.trans (joined_step h hr hc (Or.inr ⟨rfl, rfl⟩) (by
        rw [name_zero hs, name_one hs, hl]; rfl))
      simpa [hk.ne] using this
    | false =>
      simp only [hl, Bool.false_eq_true, ite_false] at ht
      obtain ⟨rfl, rfl⟩ : j = i ∧ 3 = m := by omega
      have := dead.trans (joined_step h hr (by omega) (Or.inr ⟨rfl, rfl⟩) (by
        rw [name_two, name_one hs, hl]; rfl)).symm
      simpa using this
  · rw [name_two] at ht
    obtain ⟨rfl, rfl⟩ : j = i ∧ 3 = m := by omega
    simpa using dead

private theorem wellFormed (h : 0 < G.n) : WellFormed G.inst := by
  refine ⟨by rw [rows_inst]; omega, by rw [cols_inst h]; omega, fun row hrow => ?_, ?_, ?_,
    fun p q hpq => ?_⟩
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    rw [cols_inst h, List.length_map, List.length_range]
  · rw [rows_inst, inst, List.length_map, List.length_range]
  · rw [cols_inst h, inst, List.length_map, List.length_range]
  · rw [tile_inst h, tile_inst h] at hpq
    obtain ⟨a, d, hj⟩ := joined_root h (G.name q.1 q.2)
    obtain ⟨_, _, _, _, hj⟩ := (hj _ (row_lt p.1) _ (col_lt h p.2) hpq).symm.trans
      (hj _ (row_lt q.1) _ (col_lt h q.2) rfl)
    exact hj

/-! ### Paintings -/

private theorem card_fin (n : ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter fun j : Fin n => p j = true).card = Nat.count (fun j => p j) n := by
  rw [Nat.count_eq_card_filter_range, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun j => if p j = true then 1 else 0) n

-- A painting amounts to a set `b` of black tile names.
private theorem feasible_iff (h : 0 < G.n) : TilepaintFeasible G.inst ↔ ∃ b : ℕ → Bool,
    (∀ r < 3 * G.n, Nat.count (fun c => b (G.name r c)) (18 * G.n) = G.rowSum r) ∧
    ∀ c < 18 * G.n, Nat.count (fun r => b (G.name r c)) (3 * G.n) = G.colSum c := by
  classical
  have row (r : Fin (rows G.inst)) : rowNumber G.inst r = G.rowSum r := by
    simp [rowNumber, inst, List.getD, row_lt r]
  have col (c : Fin (cols G.inst)) : colNumber G.inst c = G.colSum c := by
    simp [colNumber, inst, List.getD, col_lt h c]
  constructor
  · rintro ⟨black, ht, hr, hc⟩
    let b (t : ℕ) := decide (∃ p, tile G.inst p = t ∧ black p = true)
    have hb (p) : black p = b (G.name p.1 p.2) := by
      rw [← tile_inst h, Bool.eq_iff_iff, decide_eq_true_iff]
      exact ⟨fun hp => ⟨p, rfl, hp⟩, fun ⟨q, hq, hp⟩ => ht q p hq ▸ hp⟩
    simp only [hb, row, col] at hr hc
    refine ⟨b, fun r hr' => ?_, fun c hc' => ?_⟩
    · rw [← hr ⟨r, G.rows_inst.symm ▸ hr'⟩, ← cols_inst h, card_fin _ (fun c => b (G.name r c))]
    · rw [← hc ⟨c, (cols_inst h).symm ▸ hc'⟩, ← rows_inst, card_fin _ (fun r => b (G.name r c))]
  · rintro ⟨b, hr, hc⟩
    refine ⟨fun p => b (tile G.inst p), fun p q e => congrArg b e, fun r => ?_, fun c => ?_⟩
    · simp only [tile_inst h, row]
      rw [card_fin _ (fun c => b (G.name r c)), cols_inst h, hr _ (row_lt r)]
    · simp only [tile_inst h, col]
      rw [card_fin _ (fun r => b (G.name r c)), rows_inst, hc _ (col_lt h c)]

private theorem count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {m : ℕ}
    (h : ∀ i < m, p i ↔ q i) : Nat.count p m = Nat.count q m :=
  le_antisymm (Nat.count_mono_left fun i hi => (h i hi).mp)
    (Nat.count_mono_left fun i hi => (h i hi).mpr)

private theorem count_blocks (p : ℕ → Prop) [DecidablePred p] (m : ℕ) : Nat.count p (3 * m) =
    Nat.count (fun i => p (3 * i)) m + Nat.count (fun i => p (3 * i + 1)) m +
      Nat.count (fun i => p (3 * i + 2)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    simp only [Nat.count_succ, ih]
    ring

private theorem count_bands (p : ℕ → Prop) [DecidablePred p] (m : ℕ) : Nat.count p (3 * m) =
    Nat.count (fun s => p (0 * m + s)) m + Nat.count (fun s => p (1 * m + s)) m +
      Nat.count (fun s => p (2 * m + s)) m := by
  rw [show 3 * m = m + m + m by ring, Nat.count_add, Nat.count_add]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.two_mul]

-- The black cells of a row when no tile `4 * i + 3` is black.
private theorem count_row {b : ℕ → Bool} (hb : ∀ i < 6 * G.n, b (4 * i + 3) = false) {k s : ℕ}
    (hs : s < G.n) : Nat.count (fun c => b (G.name (k * G.n + s) c)) (18 * G.n) =
      Nat.count (fun i => b (4 * i + k)) (6 * G.n) +
        Nat.count (fun i => G.link s i ∧ b (4 * i + k)) (6 * G.n) := by
  rw [show 18 * G.n = 3 * (6 * G.n) by ring, count_blocks]
  simp only [name_zero hs, name_one hs, name_two]
  rw [Nat.count_of_forall_not (p := fun i => b (4 * i + 3)) (by simpa using hb), Nat.add_zero]
  congr 1
  refine count_congr fun i hi => ?_
  cases G.link s i <;> simp [hb i hi]

-- Every edge joins two distinct vertices below `n`, and some `r < n` is not the number of an edge.
private structure Valid (G : Graph) : Prop where
  ends : ∀ r, G.edge r = true → r < G.n ∧ G.fst r < G.n ∧ G.snd r < G.n ∧ G.fst r ≠ G.snd r
  free : ∃ r < G.n, G.edge r = false

private theorem Valid.pos (hG : G.Valid) : 0 < G.n := by
  obtain ⟨r, hr, _⟩ := hG.free
  omega

private def Proper (G : Graph) (f : ℕ → Fin 3) : Prop :=
  ∀ r, G.edge r = true → f (G.fst r) ≠ f (G.snd r)

private theorem proper_of_feasible (hG : G.Valid) (hf : TilepaintFeasible G.inst) :
    ∃ f, G.Proper f := by
  obtain ⟨b, hr, hc⟩ := (feasible_iff hG.pos).mp hf
  have hn := hG.pos
  -- The third column of a block has the number `0`.
  have white (i : ℕ) (hi : i < 6 * G.n) : b (4 * i + 3) = false := by
    have hz := hc (3 * i + 2) (by omega)
    rw [colSum, Nat.count_of_forall_not (p := fun r => G.live r (3 * i + 2)) (by simp [live]),
      Nat.count_iff_forall_not] at hz
    simpa [name_two] using hz 0 (by omega)
  -- The first column of a block consists of its three color tiles and has the number `n`.
  have black (v : ℕ) : ∃ k : Fin 3, v < G.n → b (4 * (3 * v) + k) = true := by
    by_cases hv : v < G.n
    · have hz := hc (3 * (3 * v)) (by omega)
      rw [colSum, Nat.count_of_forall (p := fun r => G.live r (3 * (3 * v))) (by simp [live])] at hz
      obtain ⟨r, hr, hb⟩ := Nat.count_ne_iff_exists.mp (hz.trans_ne hn.ne')
      obtain ⟨k, hk, s, hs, rfl⟩ := band hn hr
      rw [name_zero hs] at hb
      exact ⟨⟨k, hk⟩, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose f hf using black
  refine ⟨f, fun r hE hsame => ?_⟩
  obtain ⟨z, hz, hE'⟩ := hG.free
  obtain ⟨hr', hu, hw, hne⟩ := hG.ends r hE
  have hbu := hf _ hu
  have hbw := hf _ hw
  rw [← hsame] at hbw
  have hk := (f (G.fst r)).isLt
  generalize (f (G.fst r)).val = k at hbu hbw hk
  -- Compare row `r` of band `k` with its row `z`, which is linked to no block.
  have h₁ := hr _ (band_lt hk hr')
  have h₀ := hr _ (band_lt hk hz)
  rw [count_row white hr', rowSum, Nat.mul_add_mod_of_lt hr', hE, ite_eq_left rfl] at h₁
  rw [count_row white hz, rowSum, Nat.mul_add_mod_of_lt hz, hE', ite_eq_right (by simp),
    Nat.count_of_forall_not (p := fun i => G.link z i ∧ b (4 * i + k)) (by simp [link, hE'])] at h₀
  have h : Nat.count (fun i => G.link r i ∧ b (4 * i + k)) (6 * G.n) ≤ 1 := by omega
  rw [Nat.count_eq_card_filter_range, Finset.card_le_one] at h
  have := h (3 * G.fst r)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [link, hE], hbu⟩)
    (3 * G.snd r)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [link, hE], hbw⟩)
  omega

private theorem count_residue (g : ℕ → ℕ) {k : ℕ} (hk : k < 3) (m : ℕ) :
    Nat.count (fun i => k = (g (i / 3) + i % 3) % 3) (3 * m) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    simp only [Nat.count_succ, ih, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega,
      show (3 * m + 1) / 3 = m by omega, show (3 * m + 1) % 3 = 1 by omega,
      show (3 * m + 1 + 1) / 3 = m by omega, show (3 * m + 1 + 1) % 3 = 2 by omega]
    split_ifs <;> omega

-- Among `p ≠ q` and their third color `2 * (p + q) % 3`, each color occurs once.
private theorem third {p q k : ℕ} (hp : p < 3) (hq : q < 3) (hk : k < 3) (h : p ≠ q) :
    (if k = p then 1 else 0) + ((if k = q then 1 else 0) +
      if k = 2 * (p + q) % 3 then 1 else 0) = 1 := by
  interval_cases p <;> interval_cases q <;> interval_cases k <;> simp_all

private theorem feasible_of_proper (hG : G.Valid) {f : ℕ → Fin 3} (hf : G.Proper f) :
    TilepaintFeasible G.inst := by
  -- The block of an edge takes the third color, and the blocks `3 * x + j` with `j < 3` take the
  -- three colors in turn.
  let g (x : ℕ) : ℕ :=
    if x < G.n then f x else 2 * ((f (G.fst (x - G.n))).val + (f (G.snd (x - G.n))).val)
  let col (i : ℕ) : ℕ := (g (i / 3) + i % 3) % 3
  have hcol (i : ℕ) : col i < 3 := Nat.mod_lt _ (by omega)
  let b (t : ℕ) : Bool := decide (t % 4 = col (t / 4))
  have hb (i : ℕ) {k : ℕ} (hk : k < 4) : b (4 * i + k) = decide (k = col i) := by
    simp only [b, show (4 * i + k) % 4 = k by omega, show (4 * i + k) / 4 = i by omega]
  have white (i : ℕ) : b (4 * i + 3) = false := by
    rw [hb _ (by omega), decide_eq_false_iff_not]
    exact (hcol i).ne'
  refine (feasible_iff hG.pos).mpr ⟨b, fun r hr => ?_, fun c hc => ?_⟩
  · obtain ⟨k, hk, s, hs, rfl⟩ := band hG.pos hr
    rw [count_row (fun i _ => white i) hs, rowSum, Nat.mul_add_mod_of_lt hs]
    simp only [hb _ (show k < 4 by omega), decide_eq_true_eq]
    congr 1
    · rw [show 6 * G.n = 3 * (2 * G.n) by ring]
      exact count_residue g hk _
    · cases hE : G.edge s with
      | false => exact Nat.count_of_forall_not (by simp [link, hE])
      | true =>
        obtain ⟨_, hu, hw, hne⟩ := hG.ends s hE
        have hu' := (f (G.fst s)).isLt
        have hw' := (f (G.snd s)).isLt
        have hl : ((Finset.range (6 * G.n)).filter fun i => G.link s i = true ∧ k = col i) =
            Finset.filter (k = col ·) {3 * G.fst s, 3 * G.snd s, 3 * (G.n + s)} := by
          ext i
          simp only [link, hE, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
            Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          omega
        have h₁ : 3 * G.fst s ∉ ({3 * G.snd s, 3 * (G.n + s)} : Finset ℕ) := by
          rw [Finset.mem_insert, Finset.mem_singleton]; omega
        have h₂ : 3 * G.snd s ∉ ({3 * (G.n + s)} : Finset ℕ) := by
          rw [Finset.mem_singleton]; omega
        rw [Nat.count_eq_card_filter_range, hl, Finset.card_filter, Finset.sum_insert h₁,
          Finset.sum_insert h₂, Finset.sum_singleton]
        simpa [col, g, hu, hw, Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hw'] using
          third hu' hw' hk (Fin.val_ne_of_ne (hf s hE))
  · have part (k : ℕ) (hk : k < 3) : Nat.count (fun s => b (G.name (k * G.n + s) c)) G.n =
        if k = col (c / 3) then G.colSum c else 0 := by
      have key (s : ℕ) (hs : s < G.n) :
          b (G.name (k * G.n + s) c) = true ↔ G.live s c = true ∧ k = col (c / 3) := by
        rw [name_band hs, hb _ (by split <;> omega)]
        cases G.live s c <;> simp [(hcol (c / 3)).ne']
      split_ifs with hkc
      · exact count_congr fun s hs => (key s hs).trans (and_iff_left hkc)
      · exact Nat.count_of_forall_not fun s hs hb => hkc ((key s hs).mp hb).2
    have := hcol (c / 3)
    rw [count_bands, part 0 (by omega), part 1 (by omega), part 2 (by omega)]
    split_ifs <;> omega

-- The edges `es`, numbered from `0`.
private def ofEdges (n : ℕ) (es : List (ℕ × ℕ)) : Graph where
  n := n
  edge r := decide (r < es.length)
  fst r := (es.getD r (0, 0)).1
  snd r := (es.getD r (0, 0)).2

open Cslib.Complexity.Karp in
private theorem feasible_ofEdges {n : ℕ} {es : List (ℕ × ℕ)} (hn : es.length < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    TilepaintFeasible (ofEdges n es).inst ↔ ∃ f, ColProper f es := by
  have hget (r : ℕ) (hr : r < es.length) : es.getD r (0, 0) = es[r] := List.getD_eq_getElem _ _ hr
  have hG : (ofEdges n es).Valid := by
    refine ⟨fun r hr => ?_, es.length, hn, by simp [ofEdges]⟩
    have hr : r < es.length := of_decide_eq_true hr
    simpa only [ofEdges, hget r hr] using ⟨hr.trans hn, hb _ (List.getElem_mem hr)⟩
  have hp (f : ℕ → Fin 3) : (ofEdges n es).Proper f ↔ ColProper f es := by
    refine ⟨fun h e he => ?_, fun h r hr => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
      simpa only [ofEdges, hget r hr] using h r (decide_eq_true hr)
    · have hr : r < es.length := of_decide_eq_true hr
      simpa only [ofEdges, hget r hr] using h _ (List.getElem_mem hr)
  simp only [← hp]
  exact ⟨proper_of_feasible hG, fun ⟨_, hf⟩ => feasible_of_proper hG hf⟩

end Graph

/-! ### Writing the instance -/

section Writing

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop BinaryNatArith
open KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private abbrev Bits := List Bool

-- The number `a s` can be written in binary in polynomial time.
private abbrev PolyNat (a : Bits → ℕ) : Prop := IsPolyTime fun s => bitEncode (a s)

section

variable {a b : Bits → ℕ}

private theorem PolyNat.const (k : ℕ) : PolyNat fun _ => k := polyConst _

private theorem PolyNat.op {f : ℕ → ℕ → ℕ} (h : ∃ F : Bits → Bits, IsPolyTime F ∧
    ∀ p : ℕ × ℕ, F (bitEncode p) = bitEncode (f p.1 p.2)) (ha : PolyNat a) (hb : PolyNat b) :
    PolyNat fun s => f (a s) (b s) := by
  obtain ⟨F, hF, h⟩ := h
  have := (polyPack ha hb).comp hF
  rwa [show (F ∘ fun s => delimit (bitEncode (a s)) ++ bitEncode (b s)) =
    fun s => bitEncode (f (a s) (b s)) from funext fun s => h (a s, b s)] at this

private theorem PolyNat.add (ha : PolyNat a) (hb : PolyNat b) : PolyNat fun s => a s + b s :=
  .op natAdd_raw ha hb

private theorem PolyNat.mul (ha : PolyNat a) (hb : PolyNat b) : PolyNat fun s => a s * b s :=
  .op natMul_raw ha hb

private theorem PolyNat.div (ha : PolyNat a) (hb : PolyNat b) : PolyNat fun s => a s / b s :=
  .op natDiv_raw ha hb

private theorem PolyNat.mod (ha : PolyNat a) (hb : PolyNat b) : PolyNat fun s => a s % b s :=
  .op natMod_raw ha hb

private theorem PolyNat.ite {g : Bits → Bool} (hg : IsPolyTime g) (ha : PolyNat a)
    (hb : PolyNat b) : PolyNat fun s => if g s then a s else b s := by
  simpa only [PolyNat, apply_ite (bitEncode (α := ℕ))] using polyIte hg ha hb

private theorem PolyNat.eq (ha : PolyNat a) (hb : PolyNat b) :
    IsPolyTime fun s => decide (a s = b s) := by
  simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using polyNatEq ha hb

-- In a loop, the length of the first frame is the index, and the rest is the input of the loop.
private theorem PolyNat.count (ha : PolyCount a) {p : Bits → ℕ → Bool}
    (hp : IsPolyTime fun s => p (afterFrame s) (firstFrame s).length) :
    PolyNat fun s => Nat.count (fun i => p s i) (a s) := by
  have h : PolyCount fun s => Nat.count (fun i => p s i) (a s) := by
    unfold PolyCount
    convert polyFlatMapRange (f := fun s i => if p s i then [false] else []) ha
      (polyIte hp (polyConst [false]) (polyConst [])) using 2 with s
    dsimp only
    induction a s with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, List.range_succ, List.flatMap_append, ← ih, List.replicate_add]
      split <;> simp [*]
  exact h.binary

private theorem poly_list {A : Type} [BitstringEncoding A] (ha : PolyCount a) {f : Bits → ℕ → A}
    (hf : IsPolyTime fun s => bitEncode (f (afterFrame s) (firstFrame s).length)) :
    IsPolyTime fun s => bitEncode ((List.range (a s)).map (f s)) := by
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  exact polyFlatMapRange (f := fun s i => delimit (bitEncode (f s i))) ha (hf.comp polyDelimit)

end

-- Turn each unary number of a graph encoding into a frame. The numbers are the number of vertices
-- and then the two ends of each edge.
private def frames : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

-- On the encoding `encodeE n es`, this graph has the edges `es` (`readGraph_encodeE`).
private def readGraph (x : Bits) : Graph where
  n := x.length + 1
  edge r := frameLt (bitEncode (2 * r + 2)) (frames x)
  fst r := (frameAt (bitEncode (2 * r + 1)) (frames x)).length
  snd r := (frameAt (bitEncode (2 * r + 2)) (frames x)).length

section

variable {x : Bits → Bits} (hx : IsPolyTime x) {r i c : Bits → ℕ} (hr : PolyNat r)

include hx

private theorem poly_size : PolyCount fun s => (readGraph (x s)).n :=
  (PolyCount.length hx).add (.const 1)

private theorem poly_frames : IsPolyTime fun s => frames (x s) := hx.comp (polyScan _ _ _)

include hr

private theorem poly_edge : IsPolyTime fun s => (readGraph (x s)).edge (r s) :=
  polyFrameLt (((PolyNat.const 2).mul hr).add (.const 2)) (poly_frames hx)

private theorem poly_link (hi : PolyNat i) :
    IsPolyTime fun s => (readGraph (x s)).link (r s) (i s) := by
  have item {a : Bits → ℕ} (ha : PolyNat a) := hi.eq ((PolyNat.const 3).mul ha)
  have side (k : ℕ) := item (PolyCount.length (polyFrameAt
    (((PolyNat.const 2).mul hr).add (.const k)) (poly_frames hx))).binary
  exact .combine Bool.and (poly_edge hx hr) (.combine Bool.or
    (.combine Bool.or (side 1) (side 2)) (item (.add (poly_size hx).binary hr)))

private theorem poly_live (hc : PolyNat c) :
    IsPolyTime fun s => (readGraph (x s)).live (r s) (c s) := by
  have rem (k : ℕ) := (hc.mod (.const 3)).eq (.const k)
  exact .combine Bool.or (rem 0) (.combine Bool.and (rem 1) (poly_link hx hr (hc.div (.const 3))))

private theorem poly_name (hc : PolyNat c) :
    PolyNat fun s => (readGraph (x s)).name (r s) (c s) := by
  have hn : PolyNat _ := (poly_size hx).binary
  exact ((PolyNat.const 4).mul (hc.div (.const 3))).add
    (.ite (poly_live hx (hr.mod hn) hc) (hr.div hn) (.const 3))

private theorem poly_rowSum : PolyNat fun s => (readGraph (x s)).rowSum (r s) := by
  have hn : PolyNat _ := (poly_size hx).binary
  exact ((PolyNat.const 2).mul hn).add (.ite (poly_edge hx (hr.mod hn)) (.const 1) (.const 0))

end

private theorem poly_inst : IsPolyTime fun x => bitEncode (readGraph x).inst := by
  have hn := poly_size (polyDecode polyEncode)
  have hr := (PolyCount.const 3).mul hn
  have hc := (PolyCount.const 18).mul hn
  -- The indices of the innermost loop and of the loop around it.
  have inner := (PolyCount.length polyFirstFrame).binary
  have outer := (PolyCount.length (polyAfterFrame.comp polyFirstFrame)).binary
  have twice := polyAfterFrame.comp polyAfterFrame
  exact polyPack (poly_list hr (poly_list (polyAfterFrame.comp hc) (poly_name twice outer inner)))
    (polyPack (poly_list hr (poly_rowSum polyAfterFrame inner))
      (poly_list hc (PolyNat.count (poly_size polyAfterFrame)
        (p := fun s r => (readGraph (afterFrame s)).live r (firstFrame s).length)
        (poly_live twice inner outer))))

/-! ### The instance on graph encodings -/

private theorem frames_unary (m : ℕ) (x : Bits) :
    frames (List.replicate m true ++ false :: x) = delimit (List.replicate m true) ++ frames x := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [frames, List.replicate_succ, scan, delimit] using ih

private def endpoints (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem frames_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : frames (encodeE n es) =
    (((n :: endpoints es).map fun m => List.replicate m true).map delimit).flatten := by
  rw [encodeE_eq, frames_unary, List.map_cons, List.map_cons, List.flatten_cons]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih => simpa [edgeBits, endpoints, frames_unary] using ih

private theorem endpoints_spec (es : List (ℕ × ℕ)) (r : ℕ) : (endpoints es).length = 2 * es.length ∧
    (endpoints es).getD (2 * r) 0 = (es.getD r (0, 0)).1 ∧
    (endpoints es).getD (2 * r + 1) 0 = (es.getD r (0, 0)).2 := by
  induction es generalizing r with
  | nil => simp [endpoints]
  | cons e es ih =>
    rw [show endpoints (e :: es) = e.1 :: e.2 :: endpoints es from rfl]
    refine ⟨by simp only [List.length_cons, (ih 0).1]; ring, ?_⟩
    cases r with
    | zero => exact ⟨rfl, rfl⟩
    | succ r => exact (ih r).2

private theorem readGraph_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    readGraph (encodeE n es) = Graph.ofEdges ((encodeE n es).length + 1) es := by
  have hd (j : ℕ) : (frameAt (bitEncode (j + 1)) (frames (encodeE n es))).length =
      (endpoints es).getD j 0 := by
    rw [frameAt, frames_encodeE, undelimitBlocks_flatten_delimit]
    simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat, List.map_cons, List.getD,
      List.getElem?_cons_succ, List.getElem?_map]
    cases (endpoints es)[j]? <;> simp
  rw [readGraph, Graph.ofEdges, Graph.mk.injEq]
  refine ⟨rfl, funext fun r => ?_, funext fun r => (hd _).trans (endpoints_spec es r).2.1,
    funext fun r => (hd _).trans (endpoints_spec es r).2.2⟩
  rw [frameLt, frames_encodeE, undelimitBlocks_flatten_delimit]
  simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat, List.length_map, List.length_cons,
    (endpoints_spec es r).1, decide_eq_decide]
  omega

private theorem length_lt (n : ℕ) (es : List (ℕ × ℕ)) :
    n < (encodeE n es).length + 1 ∧ es.length < (encodeE n es).length + 1 := by
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  rw [encodeE_eq, List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem reduce_correct (x : Bits) :
    Cslib.CookLevin.satDec x = tilepaintDec (bitEncode (readGraph (reduceCol x)).inst) := by
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  obtain ⟨hn, hes⟩ := length_lt n es
  rw [satDec_eq_col3Dec_reduceCol, hx, readGraph_encodeE, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    colorable_iff_exists_colProper hb, tilepaintDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  rw [and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩,
    and_iff_right (Graph.wellFormed (Nat.succ_pos _)), Graph.feasible_ofEdges hes fun e he =>
      ⟨(hb e he).1.trans hn, (hb e he).2.1.trans hn, (hb e he).2.2⟩]

end Writing

/-- **SAT reduces to TILEPAINT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Iwamoto and Ide (2022), Theorem 1. -/
public theorem satDec_polyManyOneRed_tilepaint :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec tilepaintDec :=
  ⟨_, Cslib.Complexity.Karp.isPolyTime_reduceCol.comp poly_inst, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.Tilepaint
