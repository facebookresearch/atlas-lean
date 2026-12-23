/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# CLICKOMANIA belongs to NP

`clickomania_mem_NP`: the decision problem `clickomaniaDec` is in `Cslib.Complexity.NP`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Clickomania

-- The certificate gives the boards of a solution, with local witnesses for each move.

/-! ### Boards as tables -/

-- The entry in column `c` and row `r` of a table, `0` outside it.
private def cell (T : List (List ℕ)) (c r : ℕ) : ℕ := (T.getD c []).getD r 0

-- The number of entries in column `c` of a table.
private def height (T : List (List ℕ)) (c : ℕ) : ℕ := (T.getD c []).length

-- The pair stored in column `c` and row `r` of a table of pairs, `(0, 0)` outside it.
private def pairAt (T : List (List (ℕ × ℕ))) (c r : ℕ) : ℕ × ℕ := (T.getD c []).getD r (0, 0)

-- `q` shares an edge with `p`: consecutive in one column, or in one row of consecutive columns.
private def Neighbors (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 ∧ (q.2 + 1 = p.2 ∨ p.2 + 1 = q.2)) ∨ (q.2 = p.2 ∧ (q.1 + 1 = p.1 ∨ p.1 + 1 = q.1))

private theorem colorAt_isSome {B : Board} {p : ℕ × ℕ} :
    (colorAt B p).isSome ↔ p.2 < height B p.1 := by
  rw [colorAt, height]
  simp

private theorem colorAt_of_lt {B : Board} {p : ℕ × ℕ} (h : p.2 < height B p.1) :
    colorAt B p = some (cell B p.1 p.2) := by
  simp only [height] at h
  rw [colorAt, List.getElem?_eq_getElem h, cell, List.getD_eq_getElem _ _ h]

private theorem lt_length_of_lt_height {T : List (List ℕ)} {c r : ℕ} (h : r < height T c) :
    c < T.length := by
  by_contra hc
  rw [height, List.getD_eq_default _ _ (not_lt.mp hc)] at h
  simp at h

/-! ### Lists given by prefix counts -/

section PrefixCounts

variable (f : ℕ → Bool) (i : ℕ → ℕ) {len : ℕ}

private theorem prefix_mono (hs : ∀ r < len, i (r + 1) = i r + if f r then 1 else 0) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ len) : i a ≤ i b := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have := ih (by omega) (by omega)
      rw [hs b (by omega)]
      omega
    · rw [Nat.le_antisymm hab h]

private theorem length_filter_range (h0 : i 0 = 0)
    (hs : ∀ r < len, i (r + 1) = i r + if f r then 1 else 0) {k : ℕ} (hk : k ≤ len) :
    ((List.range k).filter f).length = i k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega), hs k (by omega)]
    cases hfk : f k <;> simp [hfk]

private theorem getElem?_filter_range (h0 : i 0 = 0)
    (hs : ∀ r < len, i (r + 1) = i r + if f r then 1 else 0) {k : ℕ} (hk : k ≤ len) {r : ℕ}
    (hr : r < k) (hf : f r = true) : ((List.range k).filter f)[i r]? = some r := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hlen := length_filter_range f i h0 hs (k := k) (by omega)
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge r k with h | h
    · have hlt : i r < ((List.range k).filter f).length := by
        have := prefix_mono f i hs (a := r + 1) (b := k) (by omega) (by omega)
        rw [hs r (by omega)] at this
        simp only [hf, ↓reduceIte] at this
        omega
      rw [List.getElem?_append_left hlt, ih (by omega) h]
    · obtain rfl : r = k := by omega
      rw [List.getElem?_append_right (by omega), hlen]
      simp [hf]

-- A list whose length is the final count and whose entry at each count is the value at the
-- counted index is the filtered map.
private theorem eq_filter_map {α : Type} (g : ℕ → α) (d : α) (h0 : i 0 = 0)
    (hs : ∀ r < len, i (r + 1) = i r + if f r then 1 else 0) {X : List α}
    (hl : X.length = i len) (he : ∀ r < len, f r = true → X.getD (i r) d = g r) :
    X = ((List.range len).filter f).map g := by
  have hK := length_filter_range f i h0 hs (k := len) le_rfl
  apply List.ext_getElem (by simp [hl, hK])
  intro t ht1 ht2
  set K := (List.range len).filter f with hKdef
  have htK : t < K.length := by simpa using ht2
  obtain ⟨hr, hfr⟩ := List.mem_filter.mp (List.getElem_mem htK)
  rw [List.mem_range] at hr
  have hidx := getElem?_filter_range f i h0 hs (k := len) le_rfl hr hfr
  rw [← hKdef, List.getElem?_eq_some_iff] at hidx
  obtain ⟨hlt, heq⟩ := hidx
  have hti : i K[t] = t := ((List.nodup_range.filter _).getElem_inj_iff).mp heq
  have hX := he _ hr hfr
  rw [hti, List.getD_eq_getElem _ _ ht1] at hX
  rw [hX, List.getElem_map]

end PrefixCounts

/-! ### What the verifier checks for one move -/

-- The checks of one move from `B` to `B'`. `D` marks the group of the root `o`: `0` outside it,
-- `1` at `o` and, at every other block of it, a value larger than at its parent in `P`, an
-- adjacent block of the same color. `I` counts in each column the blocks below a row that leave
-- the group out, and `J` counts the columns left of a column that keep a block.
private structure StepOK (B : Board) (o : ℕ × ℕ) (D : List (List ℕ)) (P : List (List (ℕ × ℕ)))
    (I : List (List ℕ)) (J : List ℕ) (B' : Board) : Prop where
  root_lt : o.2 < height B o.1
  root : cell D o.1 o.2 = 1
  root_unique : ∀ c r, r < height B c → cell D c r = 1 → c = o.1 ∧ r = o.2
  other : ∃ c r, r < height B c ∧ 1 < cell D c r
  parent : ∀ c r, r < height B c → 1 < cell D c r →
    (pairAt P c r).2 < height B (pairAt P c r).1 ∧ Neighbors (c, r) (pairAt P c r) ∧
      cell B (pairAt P c r).1 (pairAt P c r).2 = cell B c r ∧
      0 < cell D (pairAt P c r).1 (pairAt P c r).2 ∧
      cell D (pairAt P c r).1 (pairAt P c r).2 < cell D c r
  up : ∀ c r, r + 1 < height B c → cell B c (r + 1) = cell B c r →
    (0 < cell D c r ↔ 0 < cell D c (r + 1))
  right : ∀ c r, r < height B c → r < height B (c + 1) → cell B (c + 1) r = cell B c r →
    (0 < cell D c r ↔ 0 < cell D (c + 1) r)
  count_zero : ∀ c < B.length, cell I c 0 = 0
  count_succ : ∀ c r, r < height B c →
    cell I c (r + 1) = cell I c r + if cell D c r = 0 then 1 else 0
  cols_zero : J.getD 0 0 = 0
  cols_succ : ∀ c < B.length, J.getD (c + 1) 0 =
    J.getD c 0 + if ∃ r < height B c, cell D c r = 0 then 1 else 0
  length_cols : ∀ c, c + 1 = B.length → B'.length = J.getD (c + 1) 0
  length_col : ∀ c r, r + 1 = height B c → 0 < cell I c (r + 1) →
    height B' (J.getD c 0) = cell I c (r + 1)
  entry : ∀ c r, r < height B c → cell D c r = 0 →
    cell B' (J.getD c 0) (cell I c r) = cell B c r

/-! ### Soundness of one move -/

private theorem sameColorAdj_cells {B : Board} {a b : ℕ × ℕ} (h : SameColorAdj B a b) :
    a.2 < height B a.1 ∧ b.2 < height B b.1 ∧ cell B a.1 a.2 = cell B b.1 b.2 ∧
      ((a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
        (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))) := by
  rw [SameColorAdj] at h
  obtain ⟨ha, hcol, hadj⟩ := h
  have ha' := colorAt_isSome.mp ha
  have hb' := colorAt_isSome.mp (hcol ▸ ha)
  rw [colorAt_of_lt ha', colorAt_of_lt hb', Option.some.injEq] at hcol
  exact ⟨ha', hb', hcol, hadj⟩

private theorem StepOK.pos_of_inGroup {B B' : Board} {o : ℕ × ℕ} {D I : List (List ℕ)}
    {P : List (List (ℕ × ℕ))} {J : List ℕ} (h : StepOK B o D P I J B') {q : ℕ × ℕ}
    (hq : InGroup B o q) : 0 < cell D q.1 q.2 := by
  rw [InGroup] at hq
  induction hq with
  | refl => rw [h.root]; omega
  | tail _ hbc ih =>
    obtain ⟨ha, hb, hcol, hadj⟩ := sameColorAdj_cells hbc
    rename_i a b _
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at ha hb hcol hadj ih ⊢
    rcases hadj with ⟨rfl, h2 | h2⟩ | ⟨rfl, h2 | h2⟩
    · subst h2
      exact (h.up a1 a2 hb hcol.symm).mp ih
    · subst h2
      exact (h.up a1 b2 ha hcol).mpr ih
    · subst h2
      exact (h.right a1 a2 ha hb hcol.symm).mp ih
    · subst h2
      exact (h.right b1 a2 hb ha hcol).mpr ih

private theorem StepOK.inGroup_of_pos {B B' : Board} {o : ℕ × ℕ} {D I : List (List ℕ)}
    {P : List (List (ℕ × ℕ))} {J : List ℕ} (h : StepOK B o D P I J B') :
    ∀ k c r, r < height B c → cell D c r = k → 0 < k → InGroup B o (c, r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c r hr hk hpos
    rw [InGroup]
    rcases Nat.lt_or_ge 1 k with h1 | h1
    · obtain ⟨hql, hnb, hcol, hqpos, hqlt⟩ := h.parent c r hr (hk ▸ h1)
      have hq := ih _ (hk ▸ hqlt) _ _ hql rfl hqpos
      rw [InGroup] at hq
      refine hq.tail ?_
      rw [SameColorAdj, colorAt_of_lt hql, colorAt_of_lt hr, hcol]
      exact ⟨rfl, rfl, hnb⟩
    · obtain ⟨rfl, rfl⟩ := h.root_unique c r hr (by omega)
      exact Relation.ReflTransGen.refl

private theorem StepOK.inGroup_iff {B B' : Board} {o : ℕ × ℕ} {D I : List (List ℕ)}
    {P : List (List (ℕ × ℕ))} {J : List ℕ} (h : StepOK B o D P I J B') {c r : ℕ}
    (hr : r < height B c) : InGroup B o (c, r) ↔ 0 < cell D c r :=
  ⟨h.pos_of_inGroup, h.inGroup_of_pos _ c r hr rfl⟩

open Classical in
private theorem StepOK.move {B B' : Board} {o : ℕ × ℕ} {D I : List (List ℕ)}
    {P : List (List (ℕ × ℕ))} {J : List ℕ} (h : StepOK B o D P I J B') : Move B B' := by
  rw [Move]
  refine ⟨o, colorAt_isSome.mpr h.root_lt, ?_, ?_⟩
  · obtain ⟨c, r, hr, h1⟩ := h.other
    refine ⟨(c, r), fun he => ?_, h.inGroup_of_pos _ c r hr rfl (by omega)⟩
    have := h.root
    rw [← he] at this
    simp only at this
    omega
  · -- the column after the click
    let F : ℕ → List ℕ := fun c =>
      ((List.range (B.getD c []).length).filter fun r => decide (¬ InGroup B o (c, r))).map
        fun r => (B.getD c []).getD r 0
    have hsurv : ∀ c, (!(F c).isEmpty) = true ↔ ∃ r < height B c, cell D c r = 0 := by
      intro c
      have : (∃ r < height B c, cell D c r = 0) ↔ ∃ r < height B c, ¬ InGroup B o (c, r) := by
        refine exists_congr fun r => and_congr_right fun hr => ?_
        rw [h.inGroup_iff hr]
        omega
      rw [this]
      simp [F, List.filter_eq_nil_iff, height]
    have hcol : ∀ c, (∃ r < height B c, cell D c r = 0) → B'.getD (J.getD c 0) [] = F c := by
      intro c hc
      obtain ⟨r₀, hr₀, hz⟩ := hc
      apply eq_filter_map (fun r => decide (¬ InGroup B o (c, r))) (fun r => cell I c r) _ 0
        (h.count_zero c (lt_length_of_lt_height hr₀))
      · intro r hr
        rw [h.count_succ c r hr, h.inGroup_iff hr]
        by_cases h0 : cell D c r = 0 <;> simp [h0]
      · have hpos : 0 < cell I c (height B c) := by
          have hm := prefix_mono (fun r => decide (cell D c r = 0)) (fun r => cell I c r)
            (len := height B c) (fun r hr => by simpa using h.count_succ c r hr)
            (a := r₀ + 1) (b := height B c) (by omega) le_rfl
          rw [h.count_succ c r₀ hr₀] at hm
          simp only [hz, ↓reduceIte] at hm
          omega
        have := h.length_col c (height B c - 1) (by omega)
          (by rwa [show height B c - 1 + 1 = height B c by omega])
        rw [show height B c - 1 + 1 = height B c by omega] at this
        exact this
      · intro r hr hf
        have hd : cell D c r = 0 := by
          have := (h.inGroup_iff hr).not.mp (by simpa using hf)
          omega
        exact h.entry c r hr hd
    rw [click, List.filter_map]
    refine eq_filter_map (fun c => !(F c).isEmpty) (fun c => J.getD c 0) F [] h.cols_zero ?_ ?_ ?_
    · intro c hc
      rw [h.cols_succ c hc]
      by_cases hs : ∃ r < height B c, cell D c r = 0
      · simp [hs, (hsurv c).mpr hs]
      · have : (!(F c).isEmpty) = false := by
          simpa using mt (hsurv c).mp hs
        simp [hs, this]
    · have hn : 0 < B.length := by
        have := lt_length_of_lt_height h.root_lt
        omega
      have := h.length_cols (B.length - 1) (by omega)
      rwa [show B.length - 1 + 1 = B.length by omega] at this
    · intro c hc hf
      exact hcol c ((hsurv c).mp hf)


/-! ### Completeness of one move -/

private theorem getD_filter_map {α : Type} (f : ℕ → Bool) (g : ℕ → α) (d : α) {len r : ℕ}
    (hr : r < len) (hf : f r = true) :
    (((List.range len).filter f).map g).getD ((List.range r).filter f).length d = g r := by
  have h := getElem?_filter_range f (fun k => ((List.range k).filter f).length) (len := len)
    (by simp) (fun k _ => by
      simp only [List.range_succ, List.filter_append, List.length_append]
      cases hfk : f k <;> simp [hfk]) le_rfl hr hf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]
  rfl

-- The entry of a table built column by column.
private theorem cell_tab (n : ℕ) (h : ℕ → ℕ) (g : ℕ → ℕ → ℕ) {c r : ℕ} (hc : c < n)
    (hr : r < h c) :
    cell ((List.range n).map fun c => (List.range (h c)).map (g c)) c r = g c r := by
  simp [cell, hc, hr]

private theorem pairAt_tab (n : ℕ) (h : ℕ → ℕ) (g : ℕ → ℕ → ℕ × ℕ) {c r : ℕ} (hc : c < n)
    (hr : r < h c) :
    pairAt ((List.range n).map fun c => (List.range (h c)).map (g c)) c r = g c r := by
  simp [pairAt, hc, hr]

-- The adjacency graph of the blocks of a board, joining blocks of the same color that share an
-- edge.
private def groupGraph (B : Board) : SimpleGraph (ℕ × ℕ) where
  Adj := SameColorAdj B
  symm := ⟨fun a b h => by
    obtain ⟨ha, hb, hcol, hadj⟩ := sameColorAdj_cells h
    rw [SameColorAdj, colorAt_of_lt hb, colorAt_of_lt ha, hcol]
    exact ⟨rfl, rfl, by omega⟩⟩
  loopless := ⟨fun a h => by
    obtain ⟨-, -, -, hadj⟩ := sameColorAdj_cells h
    omega⟩

private theorem inGroup_iff_reachable {B : Board} {o q : ℕ × ℕ} :
    InGroup B o q ↔ (groupGraph B).Reachable o q := by
  rw [InGroup, SimpleGraph.reachable_iff_reflTransGen]
  rfl

-- A block of the group other than the root has a neighbor in the group nearer to the root.
private theorem exists_nearer {B : Board} {o q : ℕ × ℕ} (hq : InGroup B o q) (hne : q ≠ o) :
    ∃ w, SameColorAdj B w q ∧ InGroup B o w ∧
      (groupGraph B).dist o w < (groupGraph B).dist o q := by
  rw [inGroup_iff_reachable] at hq
  obtain ⟨p, -, hp⟩ := hq.exists_path_of_dist
  have key : ∀ w : (groupGraph B).Walk q o, w.length = (groupGraph B).dist o q →
      ∃ v, SameColorAdj B v q ∧ InGroup B o v ∧
        (groupGraph B).dist o v < (groupGraph B).dist o q := by
    intro w hw
    cases w with
    | nil => exact absurd rfl hne
    | cons hadj w' =>
      refine ⟨_, SimpleGraph.Adj.symm (G := groupGraph B) hadj,
        inGroup_iff_reachable.mpr ⟨w'.reverse⟩, ?_⟩
      have := SimpleGraph.dist_le w'.reverse
      rw [SimpleGraph.Walk.length_reverse] at this
      rw [SimpleGraph.Walk.length_cons] at hw
      omega
  exact key p.reverse (by rw [SimpleGraph.Walk.length_reverse, hp])

private theorem lt_height_of_inGroup {B : Board} {o q : ℕ × ℕ} (ho : o.2 < height B o.1)
    (hq : InGroup B o q) : q.2 < height B q.1 := by
  rw [InGroup] at hq
  cases hq.cases_tail with
  | inl h => exact h ▸ ho
  | inr h =>
    obtain ⟨_, -, hb⟩ := h
    exact (sameColorAdj_cells hb).2.1

open Classical in
-- The witnesses of a move: the group marks with distances, the parents and the counts.
private noncomputable def marks (B : Board) (o : ℕ × ℕ) (c r : ℕ) : ℕ :=
  if InGroup B o (c, r) then 1 + (groupGraph B).dist o (c, r) else 0

open Classical in
private noncomputable def parentOf (B : Board) (o : ℕ × ℕ) (c r : ℕ) : ℕ × ℕ :=
  if h : InGroup B o (c, r) ∧ (c, r) ≠ o then (exists_nearer h.1 h.2).choose else (0, 0)

private noncomputable def marksTab (B : Board) (o : ℕ × ℕ) : List (List ℕ) :=
  (List.range B.length).map fun c => (List.range (height B c)).map (marks B o c)

private noncomputable def parentTab (B : Board) (o : ℕ × ℕ) : List (List (ℕ × ℕ)) :=
  (List.range B.length).map fun c => (List.range (height B c)).map (parentOf B o c)

open Classical in
private noncomputable def countTab (B : Board) (o : ℕ × ℕ) : List (List ℕ) :=
  (List.range B.length).map fun c => (List.range (height B c + 1)).map fun r =>
    ((List.range r).filter fun r' => decide (marks B o c r' = 0)).length

open Classical in
private noncomputable def colsList (B : Board) (o : ℕ × ℕ) : List ℕ :=
  (List.range (B.length + 1)).map fun c =>
    ((List.range c).filter fun c' => decide (∃ r < height B c', marks B o c' r = 0)).length

private theorem sameColorAdj_of_cells {B : Board} {a b : ℕ × ℕ} (ha : a.2 < height B a.1)
    (hb : b.2 < height B b.1) (hcol : cell B a.1 a.2 = cell B b.1 b.2)
    (hadj : (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
      (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))) : SameColorAdj B a b := by
  rw [SameColorAdj, colorAt_of_lt ha, colorAt_of_lt hb, hcol]
  exact ⟨rfl, rfl, hadj⟩

private theorem inGroup_congr {B : Board} {o a b : ℕ × ℕ} (hab : SameColorAdj B a b) :
    InGroup B o a ↔ InGroup B o b := by
  simp only [inGroup_iff_reachable]
  exact ⟨fun h => h.trans (SimpleGraph.Adj.reachable (G := groupGraph B) hab),
    fun h => h.trans (SimpleGraph.Adj.reachable (G := groupGraph B)
      (SimpleGraph.Adj.symm (G := groupGraph B) hab))⟩

private theorem marks_pos {B : Board} {o : ℕ × ℕ} {c r : ℕ} :
    0 < marks B o c r ↔ InGroup B o (c, r) := by
  unfold marks
  split_ifs with h <;> simp [h]

open Classical in
private theorem stepOK_of_move {B : Board} {o : ℕ × ℕ} (ho : (colorAt B o).isSome)
    (hq : ∃ q, q ≠ o ∧ InGroup B o q) :
    StepOK B o (marksTab B o) (parentTab B o) (countTab B o) (colsList B o) (click B o) := by
  have ho' := colorAt_isSome.mp ho
  have hD : ∀ c r, r < height B c → cell (marksTab B o) c r = marks B o c r := fun c r hr =>
    cell_tab _ _ _ (lt_length_of_lt_height hr) hr
  have hI : ∀ c r, r ≤ height B c → cell (countTab B o) c r =
      ((List.range r).filter fun r' => decide (marks B o c r' = 0)).length := by
    intro c r hr
    by_cases hc : c < B.length
    · exact cell_tab _ (fun c => height B c + 1) _ hc (by omega)
    · have hcB : B.length ≤ c := not_lt.mp hc
      have h0 : height B c = 0 := by
        simp [height, List.getElem?_eq_none hcB]
      obtain rfl : r = 0 := by omega
      simp [cell, countTab, hc]
  have hJ : ∀ c ≤ B.length, (colsList B o).getD c 0 =
      ((List.range c).filter fun c' => decide (∃ r < height B c', marks B o c' r = 0)).length := by
    intro c hc
    simp [colsList, Nat.lt_succ_of_le hc]
  have hmark : ∀ c r, marks B o c r = 0 ↔ ¬ InGroup B o (c, r) := by
    intro c r
    rw [← marks_pos]
    omega
  -- the column after the click, and the columns that keep a block
  let F : ℕ → List ℕ := fun c =>
    ((List.range (B.getD c []).length).filter fun r => decide (¬ InGroup B o (c, r))).map
      fun r => (B.getD c []).getD r 0
  let S : ℕ → Bool := fun c => decide (∃ r < height B c, marks B o c r = 0)
  have hcount : ∀ c k,
      (List.range k).filter (fun r => decide (marks B o c r = 0)) =
        (List.range k).filter fun r => decide (¬ InGroup B o (c, r)) := by
    intro c k
    exact List.filter_congr fun r _ => by simp [hmark]
  have hS : ∀ c, (!(F c).isEmpty) = S c := by
    intro c
    have hiff : F c ≠ [] ↔ ∃ r < height B c, marks B o c r = 0 := by
      constructor
      · intro hne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨r, hr, -⟩ := List.mem_map.mp hx
        obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
        exact ⟨r, List.mem_range.mp hr1, (hmark c r).mpr (by simpa using hr2)⟩
      · rintro ⟨r, hr, h0⟩ he
        have hmem : (B.getD c []).getD r 0 ∈ F c :=
          List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr hr,
            by simpa using (hmark c r).mp h0⟩, rfl⟩
        rw [he] at hmem
        exact List.not_mem_nil hmem
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff, hiff]
    simp [S]
  have hclick : click B o = ((List.range B.length).filter S).map F := by
    rw [click, List.filter_map]
    congr 1
    exact List.filter_congr fun c _ => hS c
  have hcolF : ∀ c < B.length, S c = true →
      (click B o).getD ((colsList B o).getD c 0) [] = F c := by
    intro c hc hs
    rw [hJ c hc.le, hclick]
    exact getD_filter_map S F [] hc hs
  have hFlen : ∀ c, (F c).length = cell (countTab B o) c (height B c) := by
    intro c
    rw [hI c _ le_rfl, hcount c _]
    simp [F, height]
  refine
    { root_lt := ho'
      root := ?_
      root_unique := ?_
      other := ?_
      parent := ?_
      up := ?_
      right := ?_
      count_zero := ?_
      count_succ := ?_
      cols_zero := ?_
      cols_succ := ?_
      length_cols := ?_
      length_col := ?_
      entry := ?_ }
  · rw [hD _ _ ho']
    have hg : InGroup B o (o.1, o.2) := Relation.ReflTransGen.refl
    unfold marks
    simp only [hg, ↓reduceIte, SimpleGraph.dist_self]
  · intro c r hr h1
    rw [hD c r hr] at h1
    unfold marks at h1
    by_cases hg : InGroup B o (c, r)
    swap
    · simp only [hg, ↓reduceIte] at h1
      omega
    simp only [hg, ↓reduceIte] at h1
    have h0 : (groupGraph B).dist o (c, r) = 0 := by omega
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h0 with he | hn
    · exact ⟨by rw [he], by rw [he]⟩
    · exact absurd (inGroup_iff_reachable.mp hg) hn
  · obtain ⟨q, hne, hg⟩ := hq
    have hql := lt_height_of_inGroup ho' hg
    refine ⟨q.1, q.2, hql, ?_⟩
    rw [hD _ _ hql]
    unfold marks
    simp only [Prod.mk.eta, hg, ↓reduceIte]
    have := (SimpleGraph.dist_ne_zero_iff_ne_and_reachable).mpr
      ⟨Ne.symm hne, inGroup_iff_reachable.mp hg⟩
    omega
  · intro c r hr h1
    rw [hD c r hr] at h1
    have hg : InGroup B o (c, r) := marks_pos.mp (by omega)
    have hne : (c, r) ≠ o := by
      rintro he
      unfold marks at h1
      simp only [hg, ↓reduceIte] at h1
      rw [he, SimpleGraph.dist_self] at h1
      omega
    have hP : pairAt (parentTab B o) c r = (exists_nearer hg hne).choose := by
      rw [parentTab, pairAt_tab _ _ _ (lt_length_of_lt_height hr) hr]
      unfold parentOf
      simp only [hg, hne, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    obtain ⟨hadj, hwg, hlt⟩ := (exists_nearer hg hne).choose_spec
    rw [hP]
    set w := (exists_nearer hg hne).choose
    obtain ⟨hwl, -, hcol, hnb⟩ := sameColorAdj_cells hadj
    refine ⟨hwl, hnb, hcol, ?_, ?_⟩
    · rw [hD _ _ hwl]
      exact marks_pos.mpr hwg
    · rw [hD _ _ hwl, hD c r hr]
      unfold marks
      simp only [Prod.mk.eta, hwg, hg, ↓reduceIte]
      omega
  · intro c r hr hcol
    rw [hD c r (by omega), hD c (r + 1) hr, marks_pos, marks_pos]
    exact inGroup_congr (sameColorAdj_of_cells (by simpa using (show r < height B c by omega))
      (by simpa using hr) hcol.symm (Or.inl ⟨rfl, Or.inl rfl⟩))
  · intro c r hr hr' hcol
    rw [hD c r hr, hD (c + 1) r hr', marks_pos, marks_pos]
    exact inGroup_congr (sameColorAdj_of_cells (by simpa using hr) (by simpa using hr')
      hcol.symm (Or.inr ⟨rfl, Or.inl rfl⟩))
  · intro c hc
    rw [hI c 0 (Nat.zero_le _)]
    simp
  · intro c r hr
    rw [hI c (r + 1) hr, hI c r hr.le, List.range_succ, List.filter_append, List.length_append,
      hD c r hr]
    by_cases h0 : marks B o c r = 0 <;> simp [h0]
  · rw [hJ 0 (Nat.zero_le _)]
    simp
  · intro c hc
    rw [hJ (c + 1) hc, hJ c hc.le, List.range_succ, List.filter_append, List.length_append]
    have : (∃ r < height B c, cell (marksTab B o) c r = 0) ↔
        ∃ r < height B c, marks B o c r = 0 :=
      exists_congr fun r => and_congr_right fun hr => by rw [hD c r hr]
    by_cases hs : ∃ r < height B c, marks B o c r = 0 <;> simp [hs, this]
  · intro c hc
    rw [hJ (c + 1) hc.le, hc, hclick, List.length_map]
  · intro c r hr hs
    have hc : c < B.length := lt_length_of_lt_height (show r < height B c by omega)
    have hs' : S c = true := by
      rw [hI c (r + 1) hr.le] at hs
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hs
      obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
      simp only [S, decide_eq_true_eq]
      exact ⟨x, by have := List.mem_range.mp hx1; omega, by simpa using hx2⟩
    rw [height, hcolF c hc hs', hFlen, ← hr]
  · intro c r hr h0
    rw [hD c r hr] at h0
    have hc : c < B.length := lt_length_of_lt_height hr
    have hs' : S c = true := by
      simp only [S, decide_eq_true_eq]
      exact ⟨r, hr, h0⟩
    rw [cell, hcolF c hc hs', hI c r hr.le, hcount c r]
    have := getD_filter_map (fun r => decide (¬ InGroup B o (c, r)))
      (fun r => (B.getD c []).getD r 0) 0 (len := (B.getD c []).length) hr
      (by simpa using (hmark c r).mp h0)
    simpa [F, cell] using this


/-! ### The verifier on bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- Comparisons of binary payloads.
private def ltB (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

private def addB (a b c : List Bool) : Bool := decide (decodeNat a + decodeNat b = decodeNat c)

-- The binary index after `j`.
private def succB (j : List Bool) : List Bool := encodeNat (decodeNat j + 1)

-- Field `k` of a step, a list of frames: the root, the marks, the parents, the counts and the
-- column counts; the board after the move comes last, unframed.
private def field (k : ℕ) (s : List Bool) : List Bool := firstFrame (afterFrame^[k] s)

private def nextBoard (s : List Bool) : List Bool := afterFrame^[5] s

-- The frame in row `r` of column `c` of a table.
private def cellBits (T c r : List Bool) : List Bool := frameAt r (frameAt c T)

-- The checks at the block `(c, r)` of the board `B` before the move `s`.
private def rootCheck (s c r : List Bool) : Bool :=
  !decide (decodeNat (cellBits (field 1 s) c r) = decodeNat [true]) ||
    (decide (decodeNat c = decodeNat (firstFrame (field 0 s))) &&
      decide (decodeNat r = decodeNat (afterFrame (field 0 s))))

private def nearCheck (c r q1 q2 : List Bool) : Bool :=
  (decide (decodeNat q1 = decodeNat c) && (addB q2 [true] r || addB r [true] q2)) ||
    (decide (decodeNat q2 = decodeNat r) && (addB q1 [true] c || addB c [true] q1))

-- The parent `q` of the block `(c, r)`.
private def parentOK (B s c r q : List Bool) : Bool :=
  !ltB [true] (cellBits (field 1 s) c r) ||
    (frameLt (afterFrame q) (frameAt (firstFrame q) B) &&
      nearCheck c r (firstFrame q) (afterFrame q) &&
      decide (decodeNat (cellBits B (firstFrame q) (afterFrame q)) = decodeNat (cellBits B c r)) &&
      ltB [] (cellBits (field 1 s) (firstFrame q) (afterFrame q)) &&
      ltB (cellBits (field 1 s) (firstFrame q) (afterFrame q)) (cellBits (field 1 s) c r))

private def parentCheck (B s c r : List Bool) : Bool :=
  parentOK B s c r (cellBits (field 2 s) c r)

private def sameCheck (B D c r c' r' : List Bool) : Bool :=
  !frameLt r' (frameAt c' B) ||
    !decide (decodeNat (cellBits B c' r') = decodeNat (cellBits B c r)) ||
    (ltB [] (cellBits D c r) == ltB [] (cellBits D c' r'))

private def countCheck (B s c r : List Bool) : Bool :=
  addB (cellBits (field 3 s) c r)
      (if decide (decodeNat (cellBits (field 1 s) c r) = decodeNat []) then [true] else [])
      (cellBits (field 3 s) c (succB r)) &&
    (!frameCountEq (succB r) (frameAt c B) || !ltB [] (cellBits (field 3 s) c (succB r)) ||
      frameCountEq (cellBits (field 3 s) c (succB r))
        (frameAt (frameAt c (field 4 s)) (nextBoard s))) &&
    (!decide (decodeNat (cellBits (field 1 s) c r) = decodeNat []) ||
      decide (decodeNat (cellBits (nextBoard s) (frameAt c (field 4 s))
        (cellBits (field 3 s) c r)) = decodeNat (cellBits B c r)))

-- The context `v` is the column `c`, the index list, the board before the move and the step.
private def blockCheck (v r : List Bool) : Bool :=
  !frameLt r (frameAt (firstFrame v) (firstFrame (afterFrame (afterFrame v)))) ||
    (rootCheck (afterFrame (afterFrame (afterFrame v))) (firstFrame v) r &&
      parentCheck (firstFrame (afterFrame (afterFrame v))) (afterFrame (afterFrame (afterFrame v)))
        (firstFrame v) r &&
      sameCheck (firstFrame (afterFrame (afterFrame v))) (field 1 (afterFrame (afterFrame
        (afterFrame v)))) (firstFrame v) r (firstFrame v) (succB r) &&
      sameCheck (firstFrame (afterFrame (afterFrame v))) (field 1 (afterFrame (afterFrame
        (afterFrame v)))) (firstFrame v) r (succB (firstFrame v)) r &&
      countCheck (firstFrame (afterFrame (afterFrame v))) (afterFrame (afterFrame (afterFrame v)))
        (firstFrame v) r)

private def unmarkedCheck (v r : List Bool) : Bool :=
  frameLt r (frameAt (firstFrame v) (firstFrame (afterFrame (afterFrame v)))) &&
    decide (decodeNat (cellBits (field 1 (afterFrame (afterFrame (afterFrame v))))
      (firstFrame v) r) = decodeNat [])

private def otherCheck (v r : List Bool) : Bool :=
  frameLt r (frameAt (firstFrame v) (firstFrame (afterFrame (afterFrame v)))) &&
    ltB [true] (cellBits (field 1 (afterFrame (afterFrame (afterFrame v)))) (firstFrame v) r)

-- The context `u` is the index list, the board before the move and the step.
private def columnCheck (u c : List Bool) : Bool :=
  !frameLt c (firstFrame (afterFrame u)) ||
    (decide (decodeNat (cellBits (field 3 (afterFrame (afterFrame u))) c []) = decodeNat []) &&
      addB (frameAt c (field 4 (afterFrame (afterFrame u))))
        (if anyF unmarkedCheck (delimit c ++ u) (firstFrame u) then [true] else [])
        (frameAt (succB c) (field 4 (afterFrame (afterFrame u)))) &&
      (!frameCountEq (succB c) (firstFrame (afterFrame u)) ||
        frameCountEq (frameAt (succB c) (field 4 (afterFrame (afterFrame u))))
          (nextBoard (afterFrame (afterFrame u)))))

private def stepCheck (u : List Bool) : Bool :=
  frameLt (afterFrame (field 0 (afterFrame (afterFrame u))))
      (frameAt (firstFrame (field 0 (afterFrame (afterFrame u)))) (firstFrame (afterFrame u))) &&
    decide (decodeNat (cellBits (field 1 (afterFrame (afterFrame u)))
      (firstFrame (field 0 (afterFrame (afterFrame u))))
      (afterFrame (field 0 (afterFrame (afterFrame u))))) = decodeNat [true]) &&
    decide (decodeNat (frameAt [] (field 4 (afterFrame (afterFrame u)))) = decodeNat []) &&
    allF columnCheck u (firstFrame u) &&
    allF (fun u c => allF blockCheck (delimit c ++ u) (firstFrame u)) u (firstFrame u) &&
    anyF (fun u c => anyF otherCheck (delimit c ++ u) (firstFrame u)) u (firstFrame u)

-- `x` is a full rectangle with a block: it has a column, and every column is nonempty and as long
-- as the first.
private def shapeCheck (x : List Bool) : Bool :=
  frameLt [] x &&
    allF (fun x col => frameLt [] col && all2 (fun _ _ _ => true) [] col (frameAt [] x)) x x

-- The index list contains `0` and, below the bound `L`, the successor of each entry.
private def coverCheck (Idx L : List Bool) : Bool :=
  anyF (fun _ k => decide (decodeNat k = decodeNat [])) [] Idx &&
    allF (fun v k => !ltB (succB k) (firstFrame v) ||
      anyF (fun k k' => addB k [true] k') k (afterFrame v)) (delimit L ++ Idx) Idx

-- A board has at most `L` columns, each with at most `L` blocks.
private def boundCheck (L B : List Bool) : Bool :=
  !frameLt L B && allF (fun L col => !frameLt L col) L B

-- The context `v` is the index list followed by the steps; step `k + 1` starts from the board
-- after step `k`.
private def chainCheck (v k : List Bool) : Bool :=
  !frameLt (succB k) (afterFrame v) ||
    stepCheck (delimit (firstFrame v) ++
      (delimit (nextBoard (frameAt k (afterFrame v))) ++ frameAt (succB k) (afterFrame v)))

-- The certificate is the index list, the bound and the steps.
private def checkRaw (x w : List Bool) : Bool :=
  shapeCheck x && coverCheck (firstFrame w) (firstFrame (afterFrame w)) &&
    boundCheck (firstFrame (afterFrame w)) x &&
    !frameLt (firstFrame (afterFrame w)) (afterFrame (afterFrame w)) &&
    allF (fun L s => boundCheck L (nextBoard s)) (firstFrame (afterFrame w))
      (afterFrame (afterFrame w)) &&
    frameLt [] (afterFrame (afterFrame w)) &&
    stepCheck (delimit (firstFrame w) ++ (delimit x ++ frameAt [] (afterFrame (afterFrame w)))) &&
    allF chainCheck (delimit (firstFrame w) ++ afterFrame (afterFrame w)) (firstFrame w) &&
    anyF (fun _ s => !frameLt [] (nextBoard s)) [] (afterFrame (afterFrame w))


/-! ### Polynomial time on arbitrary bit strings -/

section Poly

variable {a b c d e f g h : List Bool → List Bool}

private theorem polyLtB (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => ltB (a s) (b s) := polyNatLt ha hb

private theorem polyAddB (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => addB (a s) (b s) (c s) :=
  MaximumWeightConnectedSubgraph.polyNatAdd ha hb hc

private theorem polySuccB (ha : IsPolyTime a) : IsPolyTime fun s => succB (a s) := by
  have hone : decodeNat [true] = 1 := rfl
  simpa only [succB, hone] using polyEncodeAdd ha (polyConst [true])

private theorem polyIterAfter (k : ℕ) (ha : IsPolyTime a) :
    IsPolyTime fun s => afterFrame^[k] (a s) := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih =>
    simpa only [Function.iterate_succ_apply, Function.comp_apply] using ih (ha.comp polyAfterFrame)

private theorem polyField (k : ℕ) (ha : IsPolyTime a) : IsPolyTime fun s => field k (a s) :=
  (polyIterAfter k ha).comp polyFirstFrame

private theorem polyNext (ha : IsPolyTime a) : IsPolyTime fun s => nextBoard (a s) :=
  polyIterAfter 5 ha

private theorem polyCell (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => cellBits (a s) (b s) (c s) :=
  polyFrameAt hc (polyFrameAt hb ha)

private theorem polyRoot (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => rootCheck (a s) (b s) (c s) := by
  unfold rootCheck
  exact combine Bool.or (polyNotB (polyNatEq (polyCell (polyField 1 ha) hb hc) (polyConst _)))
    (combine Bool.and (polyNatEq hb ((polyField 0 ha).comp polyFirstFrame))
      (polyNatEq hc ((polyField 0 ha).comp polyAfterFrame)))

private theorem polyNear (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c)
    (hd : IsPolyTime d) : IsPolyTime fun s => nearCheck (a s) (b s) (c s) (d s) := by
  unfold nearCheck
  have h1 := polyConst [true]
  exact combine Bool.or
    (combine Bool.and (polyNatEq hc ha) (combine Bool.or (polyAddB hd h1 hb) (polyAddB hb h1 hd)))
    (combine Bool.and (polyNatEq hd hb) (combine Bool.or (polyAddB hc h1 ha) (polyAddB ha h1 hc)))

private theorem polyParentOK (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c)
    (hd : IsPolyTime d) (he : IsPolyTime e) :
    IsPolyTime fun s => parentOK (a s) (b s) (c s) (d s) (e s) := by
  unfold parentOK
  have hD := polyField 1 hb
  have hq1 := he.comp polyFirstFrame
  have hq2 := he.comp polyAfterFrame
  exact combine Bool.or (polyNotB (polyLtB (polyConst _) (polyCell hD hc hd)))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt hq2 (polyFrameAt hq1 ha)) (polyNear hc hd hq1 hq2))
      (polyNatEq (polyCell ha hq1 hq2) (polyCell ha hc hd)))
      (polyLtB (polyConst _) (polyCell hD hq1 hq2)))
      (polyLtB (polyCell hD hq1 hq2) (polyCell hD hc hd)))

private theorem polySame (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c)
    (hd : IsPolyTime d) (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime fun s => sameCheck (a s) (b s) (c s) (d s) (e s) (f s) := by
  unfold sameCheck
  exact combine Bool.or (combine Bool.or (polyNotB (polyFrameLt hf (polyFrameAt he ha)))
    (polyNotB (polyNatEq (polyCell ha he hf) (polyCell ha hc hd))))
    (combine (· == ·) (polyLtB (polyConst _) (polyCell hb hc hd))
      (polyLtB (polyConst _) (polyCell hb he hf)))

private theorem polyCount (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c)
    (hd : IsPolyTime d) : IsPolyTime fun s => countCheck (a s) (b s) (c s) (d s) := by
  unfold countCheck
  have hD := polyField 1 hb
  have hI := polyField 3 hb
  have hjc := polyFrameAt hc (polyField 4 hb)
  have hr1 := polySuccB hd
  exact combine Bool.and (combine Bool.and
    (polyAddB (polyCell hI hc hd)
      (polyIte (polyNatEq (polyCell hD hc hd) (polyConst _)) (polyConst _) (polyConst _))
      (polyCell hI hc hr1))
    (combine Bool.or (combine Bool.or (polyNotB (polyFrameCountEq hr1 (polyFrameAt hc ha)))
      (polyNotB (polyLtB (polyConst _) (polyCell hI hc hr1))))
      (polyFrameCountEq (polyCell hI hc hr1) (polyFrameAt hjc (polyNext hb)))))
    (combine Bool.or (polyNotB (polyNatEq (polyCell hD hc hd) (polyConst _)))
      (polyNatEq (polyCell (polyNext hb) hjc (polyCell hI hc hd)) (polyCell ha hc hd)))

-- Accessors of a pair `delimit v ++ r` of a loop over rows.
private theorem polyBlock : IsPolyTime fun s => blockCheck (firstFrame s) (afterFrame s) := by
  unfold blockCheck
  have hv := polyFirstFrame
  have hr := polyAfterFrame
  have hc := hv.comp polyFirstFrame
  have hB := ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hs := ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.or (polyNotB (polyFrameLt hr (polyFrameAt hc hB)))
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyRoot hs hc hr) (polyParentOK hB hs hc hr (polyCell (polyField 2 hs) hc hr)))
      (polySame hB (polyField 1 hs) hc hr hc (polySuccB hr)))
      (polySame hB (polyField 1 hs) hc hr (polySuccB hc) hr))
      (polyCount hB hs hc hr))

private theorem polyUnmarked :
    IsPolyTime fun s => unmarkedCheck (firstFrame s) (afterFrame s) := by
  unfold unmarkedCheck
  have hv := polyFirstFrame
  have hr := polyAfterFrame
  have hc := hv.comp polyFirstFrame
  have hB := ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hs := ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (polyFrameLt hr (polyFrameAt hc hB))
    (polyNatEq (polyCell (polyField 1 hs) hc hr) (polyConst _))

private theorem polyOther : IsPolyTime fun s => otherCheck (firstFrame s) (afterFrame s) := by
  unfold otherCheck
  have hv := polyFirstFrame
  have hr := polyAfterFrame
  have hc := hv.comp polyFirstFrame
  have hB := ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hs := ((hv.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (polyFrameLt hr (polyFrameAt hc hB))
    (polyLtB (polyConst _) (polyCell (polyField 1 hs) hc hr))

private theorem polyColumn : IsPolyTime fun s => columnCheck (firstFrame s) (afterFrame s) := by
  unfold columnCheck
  have hu := polyFirstFrame
  have hc := polyAfterFrame
  have hB := (hu.comp polyAfterFrame).comp polyFirstFrame
  have hs := (hu.comp polyAfterFrame).comp polyAfterFrame
  have hJ := polyField 4 hs
  have hc1 := polySuccB hc
  exact combine Bool.or (polyNotB (polyFrameLt hc hB))
    (combine Bool.and (combine Bool.and
      (polyNatEq (polyCell (polyField 3 hs) hc (polyConst _)) (polyConst _))
      (polyAddB (polyFrameAt hc hJ)
        (polyIte (polyAnyF polyUnmarked (polyPack hc hu) (hu.comp polyFirstFrame)) (polyConst _)
          (polyConst _))
        (polyFrameAt hc1 hJ)))
      (combine Bool.or (polyNotB (polyFrameCountEq hc1 hB))
        (polyFrameCountEq (polyFrameAt hc1 hJ) (polyNext hs))))

private theorem polyStep (ha : IsPolyTime a) : IsPolyTime fun s => stepCheck (a s) := by
  unfold stepCheck
  have hB := (ha.comp polyAfterFrame).comp polyFirstFrame
  have hs := (ha.comp polyAfterFrame).comp polyAfterFrame
  have ho := polyField 0 hs
  have hIdx := ha.comp polyFirstFrame
  have hrow (P : List Bool → List Bool → Bool)
      (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
      IsPolyTime fun s => (fun u c => allF P (delimit c ++ u) (firstFrame u))
        (firstFrame s) (afterFrame s) :=
    polyAllF hP (polyPack polyAfterFrame polyFirstFrame) (polyFirstFrame.comp polyFirstFrame)
  have hrowE (P : List Bool → List Bool → Bool)
      (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
      IsPolyTime fun s => (fun u c => anyF P (delimit c ++ u) (firstFrame u))
        (firstFrame s) (afterFrame s) :=
    polyAnyF hP (polyPack polyAfterFrame polyFirstFrame) (polyFirstFrame.comp polyFirstFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt (ho.comp polyAfterFrame) (polyFrameAt (ho.comp polyFirstFrame) hB))
    (polyNatEq (polyCell (polyField 1 hs) (ho.comp polyFirstFrame) (ho.comp polyAfterFrame))
      (polyConst _)))
    (polyNatEq (polyFrameAt (polyConst _) (polyField 4 hs)) (polyConst _)))
    (polyAllF polyColumn ha hIdx))
    (polyAllF (hrow _ polyBlock) ha hIdx))
    (polyAnyF (hrowE _ polyOther) ha hIdx)

private theorem polyCheckRaw (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => checkRaw (a s) (b s) := by
  unfold checkRaw shapeCheck coverCheck boundCheck chainCheck
  have hIdx := hb.comp polyFirstFrame
  have hL := (hb.comp polyAfterFrame).comp polyFirstFrame
  have hSt := (hb.comp polyAfterFrame).comp polyAfterFrame
  have hbound : ∀ {L B : List Bool → List Bool}, IsPolyTime L → IsPolyTime B →
      IsPolyTime fun s => !frameLt (L s) (B s) && allF (fun L col => !frameLt L col) (L s) (B s) :=
    fun hL hB => combine Bool.and (polyNotB (polyFrameLt hL hB))
      (polyAllF (polyNotB (polyFrameLt polyFirstFrame polyAfterFrame)) hL hB)
  have hshape := combine Bool.and (polyFrameLt (polyConst []) ha)
    (polyAllF (P := fun x col => frameLt [] col && all2 (fun _ _ _ => true) [] col (frameAt [] x))
      (combine Bool.and (polyFrameLt (polyConst []) polyAfterFrame)
        (polyAll2 ((polyConst []).comp polyIsEmpty) (polyConst []) polyAfterFrame
          (polyFrameAt (polyConst []) polyFirstFrame))) ha ha)
  have hcover := combine Bool.and
    (polyAnyF (P := fun _ k => decide (decodeNat k = decodeNat []))
      (polyNatEq polyAfterFrame (polyConst [])) (polyConst []) hIdx)
    (polyAllF (P := fun v k => !ltB (succB k) (firstFrame v) ||
        anyF (fun k k' => addB k [true] k') k (afterFrame v))
      (combine Bool.or
        (polyNotB (polyLtB (polySuccB polyAfterFrame) (polyFirstFrame.comp polyFirstFrame)))
        (polyAnyF (P := fun k k' => addB k [true] k')
          (polyAddB polyFirstFrame (polyConst _) polyAfterFrame) polyAfterFrame
          (polyFirstFrame.comp polyAfterFrame)))
      (polyPack hL hIdx) hIdx)
  have hchain := polyAllF (P := fun v k => !frameLt (succB k) (afterFrame v) ||
      stepCheck (delimit (firstFrame v) ++ (delimit (nextBoard (frameAt k (afterFrame v))) ++
        frameAt (succB k) (afterFrame v))))
    (combine Bool.or
      (polyNotB (polyFrameLt (polySuccB polyAfterFrame) (polyFirstFrame.comp polyAfterFrame)))
      (polyStep (polyPack (polyFirstFrame.comp polyFirstFrame)
        (polyPack (polyNext (polyFrameAt polyAfterFrame (polyFirstFrame.comp polyAfterFrame)))
          (polyFrameAt (polySuccB polyAfterFrame) (polyFirstFrame.comp polyAfterFrame))))))
    (polyPack hIdx hSt) hIdx
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and hshape hcover) (hbound hL ha))
      (polyNotB (polyFrameLt hL hSt)))
    (polyAllF (P := fun L s => !frameLt L (nextBoard s) &&
        allF (fun L col => !frameLt L col) L (nextBoard s))
      (hbound polyFirstFrame (polyNext polyAfterFrame)) hL hSt))
    (polyFrameLt (polyConst []) hSt))
    (polyStep (polyPack hIdx (polyPack ha (polyFrameAt (polyConst []) hSt)))))
    hchain)
    (polyAnyF (P := fun _ s => !frameLt [] (nextBoard s))
      (polyNotB (polyFrameLt (polyConst []) (polyNext polyAfterFrame))) (polyConst []) hSt)

end Poly


/-! ### The checks on decodable strings -/

section Decode

private theorem decodeNat_succB (j : List Bool) : decodeNat (succB j) = decodeNat j + 1 := by
  simp [succB]

-- Past the last frame, `frameAt` gives the empty frame.
private theorem frameAt_eq_nil {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (hx : bitDecode (α := List α) x = some as) {j : List Bool} (h : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at hx
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hlen := length_eq_of_mapM_eq_some _ hm
  unfold frameAt
  rw [hb]
  exact List.getD_eq_default _ _ (by omega)

private theorem frameAt_getD {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    {d : α} (hx : bitDecode (α := List α) x = some as) (hd : bitDecode (α := α) [] = some d)
    (j : List Bool) : bitDecode (α := α) (frameAt j x) = some (as.getD (decodeNat j) d) := by
  rcases Nat.lt_or_ge (decodeNat j) as.length with h | h
  · rw [frameAt_decode hx h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ h, frameAt_eq_nil hx h]
    exact hd

private theorem decode_col {T : List Bool} {Tl : List (List ℕ)} (hT : bitDecode T = some Tl)
    (c : List Bool) : bitDecode (α := List ℕ) (frameAt c T) = some (Tl.getD (decodeNat c) []) :=
  frameAt_getD hT rfl c

private theorem decodeNat_cell {T : List Bool} {Tl : List (List ℕ)} (hT : bitDecode T = some Tl)
    (c r : List Bool) : decodeNat (cellBits T c r) = cell Tl (decodeNat c) (decodeNat r) := by
  exact Option.some.inj (frameAt_getD (d := 0) (decode_col hT c) rfl r)

private theorem decodeNat_at {X : List Bool} {Xl : List ℕ} (hX : bitDecode X = some Xl)
    (j : List Bool) : decodeNat (frameAt j X) = Xl.getD (decodeNat j) 0 := by
  exact Option.some.inj (frameAt_getD (d := 0) hX rfl j)

private theorem frameLt_col {T : List Bool} {Tl : List (List ℕ)} (hT : bitDecode T = some Tl)
    (r c : List Bool) : frameLt r (frameAt c T) = decide (decodeNat r < height Tl (decodeNat c)) :=
  frameLt_decode (decode_col hT c) r

private theorem frameCountEq_col {T : List Bool} {Tl : List (List ℕ)}
    (hT : bitDecode T = some Tl) (d c : List Bool) :
    frameCountEq d (frameAt c T) = decide (height Tl (decodeNat c) = decodeNat d) :=
  frameCountEq_decode (decode_col hT c) d

private theorem decode_pairCell {T : List Bool} {Tl : List (List (ℕ × ℕ))}
    (hT : bitDecode T = some Tl) (c r : List Bool) :
    decodeNat (firstFrame (cellBits T c r)) = (pairAt Tl (decodeNat c) (decodeNat r)).1 ∧
      decodeNat (afterFrame (cellBits T c r)) = (pairAt Tl (decodeNat c) (decodeNat r)).2 := by
  have hcol : bitDecode (α := List (ℕ × ℕ)) (frameAt c T) =
      some (Tl.getD (decodeNat c) []) := frameAt_getD hT rfl c
  rcases Nat.lt_or_ge (decodeNat r) (Tl.getD (decodeNat c) []).length with h | h
  · have hq := frameAt_decode hcol h
    obtain ⟨h1, h2⟩ := decode_pair_fields hq
    replace h1 := Option.some.inj h1
    replace h2 := Option.some.inj h2
    simp only [cellBits, pairAt, h1, h2, List.getD_eq_getElem _ _ h]
    exact ⟨rfl, rfl⟩
  · simp only [cellBits, frameAt_eq_nil hcol h, pairAt, List.getD_eq_default _ _ h]
    exact ⟨rfl, rfl⟩

-- The fields of a decodable step.
private theorem decode_step {s : List Bool} {o : ℕ × ℕ} {D I B' : List (List ℕ)}
    {P : List (List (ℕ × ℕ))} {J : List ℕ}
    (hs : bitDecode s = some (o, D, P, I, J, B')) :
    decodeNat (firstFrame (field 0 s)) = o.1 ∧ decodeNat (afterFrame (field 0 s)) = o.2 ∧
      bitDecode (field 1 s) = some D ∧ bitDecode (field 2 s) = some P ∧
      bitDecode (field 3 s) = some I ∧ bitDecode (field 4 s) = some J ∧
      bitDecode (nextBoard s) = some B' := by
  obtain ⟨h0, s1⟩ := decode_pair_fields hs
  obtain ⟨h1, s2⟩ := decode_pair_fields s1
  obtain ⟨h2, s3⟩ := decode_pair_fields s2
  obtain ⟨h3, s4⟩ := decode_pair_fields s3
  obtain ⟨h4, h5⟩ := decode_pair_fields s4
  obtain ⟨ho1, ho2⟩ := decode_pair_fields h0
  replace ho1 := Option.some.inj ho1
  replace ho2 := Option.some.inj ho2
  exact ⟨ho1, ho2, h1, h2, h3, h4, h5⟩

end Decode


/-! ### What the verifier checks, on decoded data -/

-- The checks at the block `(c, r)` of the board `B` before the move.
private def BlockOK (B : Board) (o : ℕ × ℕ) (D : List (List ℕ)) (P : List (List (ℕ × ℕ)))
    (I : List (List ℕ)) (J : List ℕ) (B' : Board) (c r : ℕ) : Prop :=
  r < height B c →
    (cell D c r = 1 → c = o.1 ∧ r = o.2) ∧
    (1 < cell D c r → (pairAt P c r).2 < height B (pairAt P c r).1 ∧
      Neighbors (c, r) (pairAt P c r) ∧
      cell B (pairAt P c r).1 (pairAt P c r).2 = cell B c r ∧
      0 < cell D (pairAt P c r).1 (pairAt P c r).2 ∧
      cell D (pairAt P c r).1 (pairAt P c r).2 < cell D c r) ∧
    (r + 1 < height B c → cell B c (r + 1) = cell B c r →
      (0 < cell D c r ↔ 0 < cell D c (r + 1))) ∧
    (r < height B (c + 1) → cell B (c + 1) r = cell B c r →
      (0 < cell D c r ↔ 0 < cell D (c + 1) r)) ∧
    cell I c r + (if cell D c r = 0 then 1 else 0) = cell I c (r + 1) ∧
    (height B c = r + 1 → 0 < cell I c (r + 1) → height B' (J.getD c 0) = cell I c (r + 1)) ∧
    (cell D c r = 0 → cell B' (J.getD c 0) (cell I c r) = cell B c r)

-- The checks at the column `c`.
private def ColOK (B : Board) (D I : List (List ℕ)) (J : List ℕ) (B' : Board) (Idx : List ℕ)
    (c : ℕ) : Prop :=
  c < B.length →
    cell I c 0 = 0 ∧
    J.getD c 0 + (if ∃ r ∈ Idx, r < height B c ∧ cell D c r = 0 then 1 else 0) =
      J.getD (c + 1) 0 ∧
    (B.length = c + 1 → B'.length = J.getD (c + 1) 0)

-- The checks of one move, with the indices ranging over `Idx`.
private def StepIdx (Idx : List ℕ) (B : Board) (o : ℕ × ℕ) (D : List (List ℕ))
    (P : List (List (ℕ × ℕ))) (I : List (List ℕ)) (J : List ℕ) (B' : Board) : Prop :=
  o.2 < height B o.1 ∧ cell D o.1 o.2 = 1 ∧ J.getD 0 0 = 0 ∧
    (∀ c ∈ Idx, ColOK B D I J B' Idx c) ∧ (∀ c ∈ Idx, ∀ r ∈ Idx, BlockOK B o D P I J B' c r) ∧
    ∃ c ∈ Idx, ∃ r ∈ Idx, r < height B c ∧ 1 < cell D c r

section Iff

variable {Idxb Bb s : List Bool} {Idx : List ℕ} {B B' : Board} {o : ℕ × ℕ}
  {D I : List (List ℕ)} {P : List (List (ℕ × ℕ))} {J : List ℕ}

private theorem nearCheck_iff (c r q1 q2 : List Bool) :
    nearCheck c r q1 q2 = true ↔
      Neighbors (decodeNat c, decodeNat r) (decodeNat q1, decodeNat q2) := by
  have hone : decodeNat [true] = 1 := rfl
  simp only [nearCheck, addB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [hone, Neighbors]

private theorem blockCheck_iff (hB : bitDecode Bb = some B)
    (hs : bitDecode s = some (o, D, P, I, J, B')) (c r : List Bool) :
    blockCheck (delimit c ++ (delimit Idxb ++ (delimit Bb ++ s))) r = true ↔
      BlockOK B o D P I J B' (decodeNat c) (decodeNat r) := by
  have hone : decodeNat [true] = 1 := rfl
  have hnil : decodeNat [] = 0 := rfl
  obtain ⟨ho1, ho2, hD, hP, hI, hJ, hB'⟩ := decode_step hs
  have hq := decode_pairCell hP c r
  simp only [blockCheck, rootCheck, parentCheck, parentOK, sameCheck, countCheck, nearCheck_iff,
    firstFrame_delimit, afterFrame_delimit, ltB, addB, Bool.or_assoc, Bool.and_assoc,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, beq_iff_eq, decide_eq_decide, apply_ite decodeNat]
  simp only [decodeNat_cell hD, decodeNat_cell hB, decodeNat_cell hI, decodeNat_cell hB',
    frameLt_col hB, frameCountEq_col hB, frameCountEq_col hB', decodeNat_at hJ, decodeNat_succB,
    hone, hnil, ho1, ho2, hq.1, hq.2, decide_eq_false_iff_not, decide_eq_true_eq,
    Prod.mk.eta, ← imp_iff_not_or, BlockOK]

private theorem unmarkedCheck_iff (hB : bitDecode Bb = some B)
    (hs : bitDecode s = some (o, D, P, I, J, B')) (c r : List Bool) :
    unmarkedCheck (delimit c ++ (delimit Idxb ++ (delimit Bb ++ s))) r = true ↔
      decodeNat r < height B (decodeNat c) ∧ cell D (decodeNat c) (decodeNat r) = 0 := by
  have hnil : decodeNat [] = 0 := rfl
  obtain ⟨-, -, hD, -⟩ := decode_step hs
  simp only [unmarkedCheck, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [frameLt_col hB, decodeNat_cell hD, hnil, decide_eq_true_eq]

private theorem otherCheck_iff (hB : bitDecode Bb = some B)
    (hs : bitDecode s = some (o, D, P, I, J, B')) (c r : List Bool) :
    otherCheck (delimit c ++ (delimit Idxb ++ (delimit Bb ++ s))) r = true ↔
      decodeNat r < height B (decodeNat c) ∧ 1 < cell D (decodeNat c) (decodeNat r) := by
  have hone : decodeNat [true] = 1 := rfl
  obtain ⟨-, -, hD, -⟩ := decode_step hs
  simp only [otherCheck, firstFrame_delimit, afterFrame_delimit, ltB, Bool.and_eq_true,
    decide_eq_true_eq]
  simp only [frameLt_col hB, decodeNat_cell hD, hone, decide_eq_true_eq]

private theorem columnCheck_iff (hIdx : bitDecode Idxb = some Idx) (hB : bitDecode Bb = some B)
    (hs : bitDecode s = some (o, D, P, I, J, B')) (c : List Bool) :
    columnCheck (delimit Idxb ++ (delimit Bb ++ s)) c = true ↔
      ColOK B D I J B' Idx (decodeNat c) := by
  have hone : decodeNat [true] = 1 := rfl
  have hnil : decodeNat [] = 0 := rfl
  classical
  obtain ⟨-, -, hD, -, hI, hJ, hB'⟩ := decode_step hs
  have hany : anyF unmarkedCheck (delimit c ++ (delimit Idxb ++ (delimit Bb ++ s))) Idxb =
      decide (∃ r ∈ Idx, r < height B (decodeNat c) ∧ cell D (decodeNat c) r = 0) := by
    rw [anyF_decode (Q := fun r => decide (r < height B (decodeNat c) ∧
      cell D (decodeNat c) r = 0)) hIdx]
    · rw [Bool.eq_iff_iff, List.any_eq_true]
      simp only [decide_eq_true_eq]
    · intro b r hb
      obtain rfl := Option.some.inj hb
      exact Bool.eq_iff_iff.mpr ((unmarkedCheck_iff hB hs c b).trans decide_eq_true_iff.symm)
  simp only [columnCheck, firstFrame_delimit, afterFrame_delimit, hany, addB,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, apply_ite decodeNat]
  simp only [frameLt_decode hB, frameCountEq_decode hB, frameCountEq_decode hB',
    decodeNat_cell hI, decodeNat_at hJ, decodeNat_succB, hone, hnil,
    decide_eq_false_iff_not, decide_eq_true_eq, and_assoc, ← imp_iff_not_or, ColOK]

private theorem stepCheck_iff (hIdx : bitDecode Idxb = some Idx) (hB : bitDecode Bb = some B)
    (hs : bitDecode s = some (o, D, P, I, J, B')) :
    stepCheck (delimit Idxb ++ (delimit Bb ++ s)) = true ↔ StepIdx Idx B o D P I J B' := by
  have hone : decodeNat [true] = 1 := rfl
  have hnil : decodeNat [] = 0 := rfl
  classical
  obtain ⟨ho1, ho2, hD, -, -, hJ, -⟩ := decode_step hs
  have hcol : allF columnCheck (delimit Idxb ++ (delimit Bb ++ s)) Idxb =
      decide (∀ c ∈ Idx, ColOK B D I J B' Idx c) := by
    rw [allF_decode (Q := fun c => decide (ColOK B D I J B' Idx c)) hIdx]
    · rw [Bool.eq_iff_iff, List.all_eq_true]
      simp only [decide_eq_true_eq]
    · intro b c hb
      obtain rfl := Option.some.inj hb
      exact Bool.eq_iff_iff.mpr ((columnCheck_iff hIdx hB hs b).trans decide_eq_true_iff.symm)
  have hblock : allF (fun u c => allF blockCheck (delimit c ++ u) (firstFrame u))
      (delimit Idxb ++ (delimit Bb ++ s)) Idxb =
      decide (∀ c ∈ Idx, ∀ r ∈ Idx, BlockOK B o D P I J B' c r) := by
    rw [allF_decode (Q := fun c => decide (∀ r ∈ Idx, BlockOK B o D P I J B' c r)) hIdx]
    · rw [Bool.eq_iff_iff, List.all_eq_true]
      simp only [decide_eq_true_eq]
    · intro b c hb
      obtain rfl := Option.some.inj hb
      simp only [firstFrame_delimit]
      rw [allF_decode (Q := fun r => decide (BlockOK B o D P I J B' (decodeNat b) r)) hIdx]
      · rw [Bool.eq_iff_iff, List.all_eq_true]
        simp only [decide_eq_true_eq]
      · intro b' r hb'
        obtain rfl := Option.some.inj hb'
        exact Bool.eq_iff_iff.mpr ((blockCheck_iff hB hs b b').trans decide_eq_true_iff.symm)
  have hother : anyF (fun u c => anyF otherCheck (delimit c ++ u) (firstFrame u))
      (delimit Idxb ++ (delimit Bb ++ s)) Idxb =
      decide (∃ c ∈ Idx, ∃ r ∈ Idx, r < height B c ∧ 1 < cell D c r) := by
    rw [anyF_decode (Q := fun c => decide (∃ r ∈ Idx, r < height B c ∧ 1 < cell D c r)) hIdx]
    · rw [Bool.eq_iff_iff, List.any_eq_true]
      simp only [decide_eq_true_eq]
    · intro b c hb
      obtain rfl := Option.some.inj hb
      simp only [firstFrame_delimit]
      rw [anyF_decode (Q := fun r => decide (r < height B (decodeNat b) ∧
        1 < cell D (decodeNat b) r)) hIdx]
      · rw [Bool.eq_iff_iff, List.any_eq_true]
        simp only [decide_eq_true_eq]
      · intro b' r hb'
        obtain rfl := Option.some.inj hb'
        exact Bool.eq_iff_iff.mpr ((otherCheck_iff hB hs b b').trans decide_eq_true_iff.symm)
  simp only [stepCheck, firstFrame_delimit, afterFrame_delimit, hcol, hblock, hother,
    Bool.and_eq_true, decide_eq_true_eq]
  simp only [frameLt_col hB, decodeNat_cell hD, decodeNat_at hJ, ho1, ho2, hone,
    hnil, decide_eq_true_eq, and_assoc, StepIdx]

end Iff


/-! ### Indices from a covering list -/

section Cover

variable {Idx : List ℕ} {L : ℕ} {B B' : Board} {o : ℕ × ℕ} {D I : List (List ℕ)}
  {P : List (List (ℕ × ℕ))} {J : List ℕ}

private theorem height_le_of_forall {B : Board} {L : ℕ} (h : ∀ col ∈ B, col.length ≤ L) (c : ℕ) :
    height B c ≤ L := by
  rcases Nat.lt_or_ge c B.length with hc | hc
  · rw [height, List.getD_eq_getElem _ _ hc]
    exact h _ (List.getElem_mem hc)
  · rw [height, List.getD_eq_default _ _ hc]
    simp

private theorem StepIdx.stepOK (hcov : ∀ k < L, k ∈ Idx) (hn : B.length ≤ L)
    (hh : ∀ c, height B c ≤ L) (h : StepIdx Idx B o D P I J B') : StepOK B o D P I J B' := by
  obtain ⟨hroot_lt, hroot, hcols0, hcol, hblock, hother⟩ := h
  have hmem : ∀ c r, r < height B c → c ∈ Idx ∧ r ∈ Idx := fun c r hr =>
    ⟨hcov c (by have := lt_length_of_lt_height hr; omega), hcov r (by have := hh c; omega)⟩
  have hblk : ∀ c r, r < height B c → _ := fun c r hr =>
    hblock c (hmem c r hr).1 r (hmem c r hr).2 hr
  have hex : ∀ c, (∃ r ∈ Idx, r < height B c ∧ cell D c r = 0) ↔ ∃ r < height B c, cell D c r = 0 :=
    fun c => ⟨fun ⟨r, _, hr, h0⟩ => ⟨r, hr, h0⟩,
      fun ⟨r, hr, h0⟩ => ⟨r, hcov r (by have := hh c; omega), hr, h0⟩⟩
  have hc : ∀ c < B.length, c ∈ Idx := fun c hc => hcov c (by omega)
  refine
    { root_lt := hroot_lt
      root := hroot
      root_unique := fun c r hr => (hblk c r hr).1
      other := ?_
      parent := fun c r hr => (hblk c r hr).2.1
      up := fun c r hr => (hblk c r (by omega)).2.2.1 hr
      right := fun c r hr => (hblk c r hr).2.2.2.1
      count_zero := fun c hcB => (hcol c (hc c hcB) hcB).1
      count_succ := fun c r hr => (hblk c r hr).2.2.2.2.1.symm
      cols_zero := hcols0
      cols_succ := ?_
      length_cols := fun c hcB => (hcol c (hc c (by omega)) (by omega)).2.2 hcB.symm
      length_col := fun c r hr => (hblk c r (by omega)).2.2.2.2.2.1 hr.symm
      entry := fun c r hr => (hblk c r hr).2.2.2.2.2.2 }
  · obtain ⟨c, -, r, -, hr, h1⟩ := hother
    exact ⟨c, r, hr, h1⟩
  · intro c hcB
    have := (hcol c (hc c hcB) hcB).2.1
    rw [← this]
    simp only [hex]

private theorem StepOK.stepIdx (hcov : ∀ k < L, k ∈ Idx) (hn : B.length ≤ L)
    (hh : ∀ c, height B c ≤ L)
    (h : StepOK B o D P I J B') : StepIdx Idx B o D P I J B' := by
  have hex : ∀ c, (∃ r ∈ Idx, r < height B c ∧ cell D c r = 0) ↔ ∃ r < height B c, cell D c r = 0 :=
    fun c => ⟨fun ⟨r, _, hr, h0⟩ => ⟨r, hr, h0⟩,
      fun ⟨r, hr, h0⟩ => ⟨r, hcov r (by have := hh c; omega), hr, h0⟩⟩
  refine ⟨h.root_lt, h.root, h.cols_zero, ?_, ?_, ?_⟩
  · intro c _ hc
    refine ⟨h.count_zero c hc, ?_, fun hn => h.length_cols c hn.symm⟩
    rw [h.cols_succ c hc]
    simp only [hex]
  · intro c _ r _ hr
    exact ⟨h.root_unique c r hr, h.parent c r hr, fun hr' => h.up c r hr', h.right c r hr,
      (h.count_succ c r hr).symm, fun hh' => h.length_col c r hh'.symm, h.entry c r hr⟩
  · obtain ⟨c, r, hr, h1⟩ := h.other
    exact ⟨c, hcov c (by have := lt_length_of_lt_height hr; omega), r,
      hcov r (by have := hh c; omega), hr, h1⟩

end Cover


/-! ### The whole certificate -/

local notation "StepData" =>
  (ℕ × ℕ) × List (List ℕ) × List (List (ℕ × ℕ)) × List (List ℕ) × List ℕ × List (List ℕ)

-- The checks of one move given by its data, from the board `B`.
private def StepAt (Idx : List ℕ) (B : Board) (st : StepData) : Prop :=
  StepIdx Idx B st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2

-- The checks of the verifier on decoded data: the board is a full rectangle with a block, the index
-- list covers the indices below `L`, every board has at most `L` columns of at most `L` blocks,
-- there are at most `L` moves, every move is valid from the board before it, and some move leaves
-- the empty board.
private def ValidCert (B₀ : Board) (Idx : List ℕ) (L : ℕ) (St : List StepData) : Prop :=
  0 < B₀.length ∧ (∀ col ∈ B₀, 0 < col.length ∧ col.length = (B₀.getD 0 []).length) ∧
    (0 ∈ Idx ∧ ∀ k ∈ Idx, k + 1 < L → k + 1 ∈ Idx) ∧
    (B₀.length ≤ L ∧ ∀ col ∈ B₀, col.length ≤ L) ∧ St.length ≤ L ∧
    (∀ st ∈ St, st.2.2.2.2.2.length ≤ L ∧ ∀ col ∈ st.2.2.2.2.2, col.length ≤ L) ∧
    0 < St.length ∧ StepAt Idx B₀ (St.getD 0 default) ∧
    (∀ k ∈ Idx, k + 1 < St.length →
      StepAt Idx (St.getD k default).2.2.2.2.2 (St.getD (k + 1) default)) ∧
    ∃ st ∈ St, st.2.2.2.2.2 = []

section CheckRaw

private theorem boundCheck_iff {Lb Bb : List Bool} {B : Board} (hB : bitDecode Bb = some B) :
    boundCheck Lb Bb = true ↔ B.length ≤ decodeNat Lb ∧ ∀ col ∈ B, col.length ≤ decodeNat Lb := by
  classical
  have hall : allF (fun L col => !frameLt L col) Lb Bb =
      decide (∀ col ∈ B, col.length ≤ decodeNat Lb) := by
    rw [allF_decode (Q := fun col : List ℕ => decide (col.length ≤ decodeNat Lb)) hB]
    · rw [Bool.eq_iff_iff, List.all_eq_true]
      simp only [decide_eq_true_eq]
    · intro b col hb
      rw [frameLt_decode hb, Bool.eq_iff_iff]
      simp
  rw [boundCheck, hall, frameLt_decode hB]
  simp

private theorem checkRaw_iff {x w : List Bool} {B₀ : Board} {Idx : List ℕ} {L : ℕ}
    {St : List StepData} (hx : bitDecode x = some B₀) (hw : bitDecode w = some (Idx, L, St)) :
    checkRaw x w = true ↔ ValidCert B₀ Idx L St := by
  have hnil : decodeNat [] = 0 := rfl
  classical
  obtain ⟨hIdx, hrest⟩ := decode_pair_fields hw
  obtain ⟨hL, hSt⟩ := decode_pair_fields hrest
  replace hL := Option.some.inj hL
  set Idxb := firstFrame w
  set Lb := firstFrame (afterFrame w)
  set Sb := afterFrame (afterFrame w)
  -- the shape of the board
  have hshape : shapeCheck x = decide (0 < B₀.length ∧
      ∀ col ∈ B₀, 0 < col.length ∧ col.length = (B₀.getD 0 []).length) := by
    have h0 : bitDecode (α := List ℕ) (frameAt [] x) = some (B₀.getD 0 []) :=
      frameAt_getD hx rfl []
    have hall : allF (fun x col => frameLt [] col && all2 (fun _ _ _ => true) [] col (frameAt [] x))
        x x = decide (∀ col ∈ B₀, 0 < col.length ∧ col.length = (B₀.getD 0 []).length) := by
      rw [allF_decode (Q := fun col : List ℕ =>
        decide (0 < col.length ∧ col.length = (B₀.getD 0 []).length)) hx]
      · rw [Bool.eq_iff_iff, List.all_eq_true]
        simp only [decide_eq_true_eq]
      · intro b col hb
        have hT : ∀ l : List (ℕ × ℕ), (l.all fun _ => true) = true :=
          fun l => List.all_eq_true.mpr fun _ _ => rfl
        rw [frameLt_decode hb, all2_decode (Q := fun _ _ => true) hb h0 (fun _ _ _ _ _ _ => rfl),
          hT, Bool.and_true, hnil, Bool.decide_and]
    rw [shapeCheck, hall, frameLt_decode hx, hnil, Bool.eq_iff_iff]
    simp
  -- the index list covers the indices below `L`
  have hcover : coverCheck Idxb Lb = decide (0 ∈ Idx ∧ ∀ k ∈ Idx, k + 1 < L → k + 1 ∈ Idx) := by
    have hzero :
        anyF (fun _ k => decide (decodeNat k = decodeNat [])) [] Idxb = decide (0 ∈ Idx) := by
      rw [anyF_decode (Q := fun k => decide (k = 0)) hIdx]
      · rw [Bool.eq_iff_iff, List.any_eq_true]
        simp
      · intro b k hb
        obtain rfl := Option.some.inj hb
        rfl
    have hsucc : allF (fun v k => !ltB (succB k) (firstFrame v) ||
        anyF (fun k k' => addB k [true] k') k (afterFrame v)) (delimit Lb ++ Idxb) Idxb =
        decide (∀ k ∈ Idx, k + 1 < L → k + 1 ∈ Idx) := by
      rw [allF_decode (Q := fun k => decide (k + 1 < L → k + 1 ∈ Idx)) hIdx]
      · rw [Bool.eq_iff_iff, List.all_eq_true]
        simp only [decide_eq_true_eq]
      · intro b k hb
        obtain rfl := Option.some.inj hb
        have hany :
            anyF (fun k k' => addB k [true] k') b Idxb = decide (decodeNat b + 1 ∈ Idx) := by
          rw [anyF_decode (Q := fun k' => decide (decodeNat b + 1 = k')) hIdx]
          · rw [Bool.eq_iff_iff, List.any_eq_true]
            simp
          · intro b' k' hb'
            obtain rfl := Option.some.inj hb'
            rfl
        rw [firstFrame_delimit, afterFrame_delimit, hany, ltB, decodeNat_succB, hL,
          Bool.eq_iff_iff]
        simp [imp_iff_not_or]
    rw [coverCheck, hzero, hsucc, Bool.eq_iff_iff]
    simp
  -- the bounds
  have hsteps : allF (fun L s => boundCheck L (nextBoard s)) Lb Sb =
      decide (∀ st ∈ St, st.2.2.2.2.2.length ≤ L ∧ ∀ col ∈ st.2.2.2.2.2, col.length ≤ L) := by
    rw [allF_decode (Q := fun st : StepData =>
      decide (st.2.2.2.2.2.length ≤ L ∧ ∀ col ∈ st.2.2.2.2.2, col.length ≤ L)) hSt]
    · rw [Bool.eq_iff_iff, List.all_eq_true]
      simp only [decide_eq_true_eq]
    · rintro b ⟨o, D, P, I, J, B'⟩ hb
      obtain ⟨-, -, -, -, -, -, hB'⟩ := decode_step hb
      exact Bool.eq_iff_iff.mpr (by rw [boundCheck_iff hB', hL, decide_eq_true_iff])
  -- the moves
  have hget : ∀ j : List Bool, decodeNat j < St.length →
      bitDecode (α := StepData) (frameAt j Sb) = some (St.getD (decodeNat j) default) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode hSt hj
  have hstep : ∀ j : List Bool, decodeNat j < St.length → ∀ {Bb : List Bool} {B : Board},
      bitDecode Bb = some B → stepCheck (delimit Idxb ++ (delimit Bb ++ frameAt j Sb)) =
        decide (StepAt Idx B (St.getD (decodeNat j) default)) := by
    intro j hj Bb B hB
    have h := hget j hj
    generalize St.getD (decodeNat j) default = st at h
    obtain ⟨o, D, P, I, J, B'⟩ := st
    exact Bool.eq_iff_iff.mpr ((stepCheck_iff hIdx hB h).trans decide_eq_true_iff.symm)
  have hchain : allF chainCheck (delimit Idxb ++ Sb) Idxb = decide (∀ k ∈ Idx, k + 1 < St.length →
      StepAt Idx (St.getD k default).2.2.2.2.2 (St.getD (k + 1) default)) := by
    rw [allF_decode (Q := fun k => decide (k + 1 < St.length →
      StepAt Idx (St.getD k default).2.2.2.2.2 (St.getD (k + 1) default))) hIdx]
    · rw [Bool.eq_iff_iff, List.all_eq_true]
      simp only [decide_eq_true_eq]
    · intro b k hb
      obtain rfl := Option.some.inj hb
      rw [chainCheck, firstFrame_delimit, afterFrame_delimit, frameLt_decode hSt, decodeNat_succB]
      by_cases hk : decodeNat b + 1 < St.length
      · have hcur := hget b (by omega)
        generalize hst : St.getD (decodeNat b) default = st at hcur
        obtain ⟨o, D, P, I, J, B'⟩ := st
        obtain ⟨-, -, -, -, -, -, hB'⟩ := decode_step hcur
        rw [hstep (succB b) (by rw [decodeNat_succB]; exact hk) hB', decodeNat_succB]
        simp [hk]
      · simp [hk]
  have hfin : anyF (fun _ s => !frameLt [] (nextBoard s)) [] Sb =
      decide (∃ st ∈ St, st.2.2.2.2.2 = []) := by
    rw [anyF_decode (Q := fun st : StepData => decide (st.2.2.2.2.2 = [])) hSt]
    · rw [Bool.eq_iff_iff, List.any_eq_true]
      simp only [decide_eq_true_eq]
    · rintro b ⟨o, D, P, I, J, B'⟩ hb
      obtain ⟨-, -, -, -, -, -, hB'⟩ := decode_step hb
      rw [frameLt_decode hB', hnil, Bool.eq_iff_iff]
      simp [List.length_pos_iff]
  simp only [checkRaw]
  rw [hshape, hcover, hsteps, hchain, hfin, frameLt_decode hSt, frameLt_decode hSt, hnil,
    hL]
  have hL' : decodeNat (firstFrame (afterFrame w)) = L := hL
  by_cases hpos : 0 < St.length
  · rw [hstep [] (by rw [hnil]; exact hpos) hx, hnil]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      boundCheck_iff hx, hL', not_lt, ValidCert, hpos, true_and, and_assoc]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      boundCheck_iff hx, not_lt, ValidCert, hpos, false_and, and_false]

end CheckRaw


/-! ### Soundness -/

private theorem ValidCert.sound {B₀ : Board} {Idx : List ℕ} {L : ℕ} {St : List StepData}
    (h : ValidCert B₀ Idx L St) : WellFormed B₀ ∧ ClickomaniaFeasible B₀ := by
  obtain ⟨hn, hcols, ⟨h0, hs⟩, ⟨hnL, hcolL⟩, hmL, hstL, -, hfirst, hchain, hfin⟩ := h
  have hcov : ∀ k < L, k ∈ Idx := by
    intro k hk
    induction k with
    | zero => exact h0
    | succ k ih => exact hs k (ih (by omega)) hk
  refine ⟨?_, ?_⟩
  · rw [WellFormed]
    refine ⟨List.ne_nil_of_length_pos hn, fun col hc =>
      ⟨List.ne_nil_of_length_pos (hcols col hc).1, ?_⟩⟩
    rw [(hcols col hc).2]
    cases B₀ <;> rfl
  · rw [ClickomaniaFeasible]
    have hreach : ∀ k < St.length,
        Relation.ReflTransGen Move B₀ (St.getD k default).2.2.2.2.2 := by
      intro k hk
      induction k with
      | zero => exact .single (StepIdx.stepOK hcov hnL (height_le_of_forall hcolL) hfirst).move
      | succ k ih =>
        have hmem : St.getD k default ∈ St := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
        obtain ⟨hl, hcl⟩ := hstL _ hmem
        exact (ih (by omega)).tail
          (StepIdx.stepOK hcov hl (height_le_of_forall hcl) (hchain k (hcov k (by omega)) hk)).move
    obtain ⟨st, hst, he⟩ := hfin
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hst
    have := hreach k hk
    rwa [List.getD_eq_getElem _ _ hk, he] at this

/-! ### Completeness -/

-- A board with at most `X` columns of at most `X` blocks, of colors below `2 ^ (X + 1)`.
private def BoardBound (X : ℕ) (B : Board) : Prop :=
  B.length ≤ X ∧ ∀ col ∈ B, col.length ≤ X ∧ ∀ v ∈ col, v < 2 ^ (X + 1)

-- The number of blocks of a board.
private def total (B : Board) : ℕ := (B.map List.length).sum

private theorem total_eq (B : Board) :
    total B = ((List.range B.length).map fun c => height B c).sum := by
  unfold total
  congr 1
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < B.length := by simpa using h1
  simp [height, List.getElem?_eq_getElem hk]

private theorem sum_filter_nonempty (l : List (List ℕ)) :
    ((l.filter fun col => !col.isEmpty).map List.length).sum = (l.map List.length).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | nil => simpa using ih
    | cons b a => simp [ih]

open Classical in
private theorem click_columns (B : Board) (o : ℕ × ℕ) {col : List ℕ} (h : col ∈ click B o) :
    ∃ c < B.length, col.length ≤ height B c ∧ ∀ v ∈ col, v ∈ B.getD c [] := by
  rw [click] at h
  obtain ⟨h1, -⟩ := List.mem_filter.mp h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h1
  refine ⟨c, List.mem_range.mp hc, ?_, ?_⟩
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [height])
  · intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hr1, -⟩ := List.mem_filter.mp hr
    have hr' : r < (B.getD c []).length := List.mem_range.mp hr1
    rw [List.getD_eq_getElem _ _ hr']
    exact List.getElem_mem hr'

private theorem BoardBound.click {X : ℕ} {B : Board} (h : BoardBound X B) (o : ℕ × ℕ) :
    BoardBound X (click B o) := by
  obtain ⟨hn, hcols⟩ := h
  refine ⟨?_, fun col hcol => ?_⟩
  · rw [Clickomania.click]
    exact (List.length_filter_le _ _).trans (by simpa using hn)
  · obtain ⟨c, hc, hlen, hmem⟩ := click_columns B o hcol
    have hB : B.getD c [] ∈ B := by
      rw [List.getD_eq_getElem _ _ hc]
      exact List.getElem_mem hc
    exact ⟨hlen.trans (by simpa [height] using (hcols _ hB).1),
      fun v hv => (hcols _ hB).2 v (hmem v hv)⟩

open Classical in
private theorem total_click_lt {B : Board} {o : ℕ × ℕ} (ho : (colorAt B o).isSome) :
    total (click B o) < total B := by
  have ho' := colorAt_isSome.mp ho
  have hn := lt_length_of_lt_height ho'
  rw [click, total, sum_filter_nonempty, total_eq, List.map_map]
  refine List.sum_lt_sum _ _ (fun c _ => ?_) ⟨o.1, List.mem_range.mpr hn, ?_⟩
  · simp only [Function.comp_apply, List.length_map, height]
    exact (List.length_filter_le _ _).trans (by simp)
  · simp only [Function.comp_apply, List.length_map, height]
    have hg : InGroup B o (o.1, o.2) := .refl
    have h := (List.length_filter_lt_length_iff_exists (l := List.range (B.getD o.1 []).length)
      (p := fun r => decide (¬ InGroup B o (o.1, r)))).mpr
      ⟨o.2, List.mem_range.mpr ho', by simpa using hg⟩
    simpa using h

-- The vertices of a walk in the adjacency graph from a block are blocks.
private theorem support_lt {B : Board} :
    ∀ {u v : ℕ × ℕ} (p : (groupGraph B).Walk u v), u.2 < height B u.1 →
      ∀ w ∈ p.support, w.2 < height B w.1
  | _, _, .nil, hu, w, hw => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | _, _, .cons h p, hu, w, hw => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hu
    · exact support_lt p (sameColorAdj_cells h).2.1 w hw

private theorem dist_lt {B : Board} {o q : ℕ × ℕ} (ho : o.2 < height B o.1)
    (hq : InGroup B o q) {K : ℕ} (hK : ∀ c, height B c ≤ K) :
    (groupGraph B).dist o q + 1 ≤ B.length * K := by
  obtain ⟨p, hp, hlen⟩ := (inGroup_iff_reachable.mp hq).exists_path_of_dist
  have hsub : p.support.toFinset ⊆ Finset.range B.length ×ˢ Finset.range K := by
    intro w hw
    have hw' := support_lt p ho w (List.mem_toFinset.mp hw)
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨lt_length_of_lt_height hw', lt_of_lt_of_le hw' (hK _)⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support,
    Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  omega

/-! ### The certificate has polynomial length -/

-- A table built column by column, with at most `E` columns of at most `E` entries, each encoded
-- in at most `m` bits.
private theorem enc_tab_le {α : Type} [BitstringEncoding α] {n E m : ℕ} {h : ℕ → ℕ}
    {g : ℕ → ℕ → α} (hn : n ≤ E) (hh : ∀ c < n, h c ≤ E)
    (hg : ∀ c < n, ∀ r < h c, (bitEncode (g c r)).length ≤ m) :
    (bitEncode ((List.range n).map fun c => (List.range (h c)).map (g c))).length ≤
      E * (2 * (E * (2 * m + 1)) + 1) := by
  refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ fun col hcol => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hn))
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcol
  have hc' := List.mem_range.mp hc
  refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hh c hc'))
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
  exact hg c hc' r (List.mem_range.mp hr)

-- The bound on the encoding of one move, for boards in `BoardBound (E - 1)`.
private def stepBound (E : ℕ) : ℕ :=
  2 * (3 * (2 * E) + 1) + 1 + (2 * (E * (2 * (E * (2 * (2 * E) + 1)) + 1)) + 1) +
    (2 * (E * (2 * (E * (2 * (3 * (2 * E) + 1) + 1)) + 1)) + 1) +
    (2 * (E * (2 * (E * (2 * (2 * E) + 1)) + 1)) + 1) + (2 * (E * (2 * (2 * E) + 1)) + 1) +
    E * (2 * (E * (2 * (2 * E) + 1)) + 1)

private theorem two_pow_bound {v X : ℕ} (h : v ≤ X * X) : v < 2 ^ (2 * (X + 1)) := by
  have h1 : X < 2 ^ X := Nat.lt_two_pow_self
  have h2 : X * X < 2 ^ X * 2 ^ X := Nat.mul_lt_mul'' h1 h1
  have h3 : 2 ^ X * 2 ^ X ≤ 2 ^ (2 * (X + 1)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem parentOf_cases (B : Board) (o : ℕ × ℕ) (c r : ℕ) :
    parentOf B o c r = (0, 0) ∨ SameColorAdj B (parentOf B o c r) (c, r) := by
  unfold parentOf
  split_ifs with hg
  · exact Or.inr (exists_nearer hg.1 hg.2).choose_spec.1
  · exact Or.inl rfl

-- The data of the move from `B` that clicks `o`.
private noncomputable def moveData (B : Board) (o : ℕ × ℕ) : StepData :=
  (o, marksTab B o, parentTab B o, countTab B o, colsList B o, click B o)

private theorem enc_moveData_le {X : ℕ} {B : Board} (hB : BoardBound X B) {o : ℕ × ℕ}
    (ho : o.2 < height B o.1) : (bitEncode (moveData B o)).length ≤ stepBound (X + 1) := by
  classical
  obtain ⟨hn, hcols⟩ := hB
  have hh : ∀ c, height B c ≤ X := height_le_of_forall fun col hc => (hcols col hc).1
  set E := X + 1
  have hsmall : ∀ {v : ℕ}, v ≤ X * X → (bitEncode v).length ≤ 2 * E := fun hv =>
    (BinaryNatEncoding.length_bitEncode _).trans_le (Nat.size_le.mpr (two_pow_bound hv))
  have hX : X ≤ X * X ∨ X = 0 := by
    rcases Nat.eq_zero_or_pos X with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left X h)
  have hle : ∀ {v : ℕ}, v ≤ X → (bitEncode v).length ≤ 2 * E := fun hv => by
    rcases hX with h | h
    · exact hsmall (hv.trans h)
    · subst h
      exact hsmall (by simpa using hv)
  have hpair : ∀ {p : ℕ × ℕ}, p.1 ≤ X → p.2 ≤ X → (bitEncode p).length ≤ 3 * (2 * E) + 1 := by
    rintro ⟨u, v⟩ hu hv
    simp only at hu hv
    change (delimit (bitEncode u) ++ bitEncode v).length ≤ _
    rw [List.length_append, length_delimit]
    have := hle hu
    have := hle hv
    omega
  -- the parts
  have ho1 : o.1 ≤ X := by have := lt_length_of_lt_height ho; omega
  have ho2 : o.2 ≤ X := by have := hh o.1; omega
  have hD : (bitEncode (marksTab B o)).length ≤ E * (2 * (E * (2 * (2 * E) + 1)) + 1) := by
    apply enc_tab_le (by omega) (fun c _ => by have := hh c; omega)
    intro c _ r hr
    apply hsmall
    unfold marks
    split_ifs with hg
    · have := dist_lt ho hg hh
      calc 1 + (groupGraph B).dist o (c, r) ≤ B.length * X := by omega
        _ ≤ X * X := Nat.mul_le_mul_right _ hn
    · exact Nat.zero_le _
  have hP : (bitEncode (parentTab B o)).length ≤
      E * (2 * (E * (2 * (3 * (2 * E) + 1) + 1)) + 1) := by
    apply enc_tab_le (by omega) (fun c _ => by have := hh c; omega)
    intro c _ r hr
    rcases parentOf_cases B o c r with h | h
    · rw [h]
      exact hpair (Nat.zero_le _) (Nat.zero_le _)
    · obtain ⟨hwl, -, -, -⟩ := sameColorAdj_cells h
      have h1 := lt_length_of_lt_height hwl
      have h2 := hh (parentOf B o c r).1
      exact hpair (by omega) (by omega)
  have hI : (bitEncode (countTab B o)).length ≤ E * (2 * (E * (2 * (2 * E) + 1)) + 1) := by
    apply enc_tab_le (by omega) (fun c _ => by have := hh c; omega)
    intro c _ r hr
    apply hle
    have := (List.length_filter_le (fun r' => decide (marks B o c r' = 0)) (List.range r))
    simp only [List.length_range] at this
    have := hh c
    omega
  have hJ : (bitEncode (colsList B o)).length ≤ E * (2 * (2 * E) + 1) := by
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ (by simp [colsList]; omega))
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    apply hle
    have := (List.length_filter_le (fun c' => decide (∃ r < height B c', marks B o c' r = 0))
      (List.range c))
    simp only [List.length_range] at this
    have := List.mem_range.mp hc
    omega
  have hB' : (bitEncode (click B o)).length ≤ E * (2 * (E * (2 * (2 * E) + 1)) + 1) := by
    obtain ⟨hn', hcols'⟩ := BoardBound.click ⟨hn, hcols⟩ o
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ fun col hcol => ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ fun v hv => ?_).trans
      (Nat.mul_le_mul_right _ (by have := (hcols' col hcol).1; omega))
    exact (BinaryNatEncoding.length_bitEncode _).trans_le (Nat.size_le.mpr
      (lt_of_lt_of_le ((hcols' col hcol).2 v hv) (Nat.pow_le_pow_right (by norm_num) (by omega))))
  have ho' : (bitEncode o).length ≤ 3 * (2 * E) + 1 := hpair ho1 ho2
  change (delimit (bitEncode o) ++ (delimit (bitEncode (marksTab B o)) ++
    (delimit (bitEncode (parentTab B o)) ++ (delimit (bitEncode (countTab B o)) ++
      (delimit (bitEncode (colsList B o)) ++ bitEncode (click B o)))))).length ≤ _
  simp only [List.length_append, length_delimit]
  unfold stepBound
  omega

private theorem exists_run {X : ℕ} {B : Board} (hreach : Relation.ReflTransGen Move B [])
    (hne : B ≠ []) (hB : BoardBound X B) :
    ∃ St : List StepData, 0 < St.length ∧ St.length ≤ total B ∧
      StepAt (List.range (X + 1)) B (St.getD 0 default) ∧
      (∀ k, k + 1 < St.length →
        StepAt (List.range (X + 1)) (St.getD k default).2.2.2.2.2 (St.getD (k + 1) default)) ∧
      (∃ st ∈ St, st.2.2.2.2.2 = []) ∧
      ∀ st ∈ St, BoardBound X st.2.2.2.2.2 ∧ (bitEncode st).length ≤ stepBound (X + 1) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head a c hmove _ ih =>
    obtain ⟨o, ho, hq, hc⟩ := hmove
    subst hc
    have hcov : ∀ k < X + 1, k ∈ List.range (X + 1) := fun k hk => List.mem_range.mpr hk
    have hstep : StepAt (List.range (X + 1)) a (moveData a o) :=
      (stepOK_of_move ho hq).stepIdx hcov (by have := hB.1; omega)
        (fun c => by have := height_le_of_forall (fun col hc => (hB.2 col hc).1) c; omega)
    have hlt := total_click_lt ho
    have henc := enc_moveData_le hB (colorAt_isSome.mp ho)
    have hB₁ := hB.click o
    by_cases hc0 : click a o = []
    · refine ⟨[moveData a o], by simp, by simp; omega, by simpa using hstep, by simp,
        ⟨_, List.mem_singleton_self _, hc0⟩, ?_⟩
      intro st hst
      rw [List.mem_singleton] at hst
      subst hst
      exact ⟨hB₁, henc⟩
    · obtain ⟨St, -, hlen, hfirst, hchain, hfin, hall⟩ := ih hc0 hB₁
      refine ⟨moveData a o :: St, by simp, by simp; omega, by simpa using hstep, ?_,
        ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa [moveData] using hfirst
        | succ k => simpa using hchain k (by simpa using hk)
      · obtain ⟨st, hst, he⟩ := hfin
        exact ⟨st, List.mem_cons_of_mem _ hst, he⟩
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hst
        · exact ⟨hB₁, henc⟩
        · exact hall st hst

-- The board decoded from `x` has at most `|x|` columns, blocks and bits per color.
private theorem boardBound_of_decode {x : List Bool} {B : Board} (hx : bitDecode x = some B) :
    BoardBound x.length B ∧ total B ≤ x.length := by
  have htot : total B ≤ x.length :=
    sum_le_of_decode List.length (fun b col hb => decoded_list_length_le hb) hx
  have hsz : ((B.map fun col : List ℕ => (col.map fun v => v.size - 1).sum).sum) ≤ x.length := by
    refine sum_le_of_decode _ (fun b col hb => ?_) hx
    refine sum_le_of_decode _ (fun b' v hv => ?_) hb
    have := MaximumWeightConnectedSubgraph.size_decodeNat_le b'
    obtain rfl := Option.some.inj hv
    omega
  refine ⟨⟨decoded_list_length_le hx, fun col hc => ⟨?_, fun v hv => ?_⟩⟩, htot⟩
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hc)
    exact this.trans htot
  · have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : ℕ => v.size - 1) hv)
    have h2 := List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun col : List ℕ => (col.map fun v => v.size - 1).sum) hc)
    exact Nat.size_le.mp (by omega)

private theorem exists_cert {x : List Bool} {B₀ : Board} (hx : bitDecode x = some B₀)
    (hw : WellFormed B₀) (hf : ClickomaniaFeasible B₀) :
    ∃ (Idx : List ℕ) (L : ℕ) (St : List StepData), ValidCert B₀ Idx L St ∧
      (bitEncode (Idx, L, St)).length ≤ 320 * (x.length + 1) ^ 4 := by
  obtain ⟨hB, htot⟩ := boardBound_of_decode hx
  rw [WellFormed] at hw
  rw [ClickomaniaFeasible] at hf
  obtain ⟨St, hpos, hlen, hfirst, hchain, hfin, hall⟩ := exists_run hf hw.1 hB
  set X := x.length
  refine ⟨List.range (X + 1), X + 1, St, ?_, ?_⟩
  · refine ⟨List.length_pos_iff.mpr hw.1, fun col hc => ⟨List.length_pos_iff.mpr (hw.2 col hc).1,
      by rw [(hw.2 col hc).2]; cases B₀ <;> rfl⟩, ⟨List.mem_range.mpr (by omega),
      fun k _ hk => List.mem_range.mpr hk⟩, ⟨by have := hB.1; omega,
      fun col hc => by have := (hB.2 col hc).1; omega⟩, by omega, fun st hst => ?_, hpos, hfirst,
      fun k _ hk => hchain k hk, hfin⟩
    obtain ⟨hn, hcols⟩ := (hall st hst).1
    exact ⟨by omega, fun col hc => by have := (hcols col hc).1; omega⟩
  · have hIdx : (bitEncode (List.range (X + 1))).length ≤ (X + 1) * (2 * (X + 1) + 1) := by
      refine (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ fun k hk => ?_).trans
        (Nat.mul_le_mul_right _ (by simp))
      exact (BinaryNatEncoding.length_bitEncode _).trans_le (Nat.size_le.mpr
        (lt_of_lt_of_le (List.mem_range.mp hk) (Nat.lt_two_pow_self).le))
    have hL : (bitEncode (X + 1)).length ≤ X + 1 :=
      (BinaryNatEncoding.length_bitEncode _).trans_le (Nat.size_le.mpr Nat.lt_two_pow_self)
    have hSt : (bitEncode St).length ≤ (X + 1) * (2 * stepBound (X + 1) + 1) :=
      (MaximumWeightConnectedSubgraph.length_encode_list_le _ _ fun st hst => (hall st hst).2).trans
        (Nat.mul_le_mul_right _ (by omega))
    change (delimit (bitEncode (List.range (X + 1))) ++
      (delimit (bitEncode (X + 1)) ++ bitEncode St)).length ≤ _
    simp only [List.length_append, length_delimit]
    have hE : 1 ≤ X + 1 := by omega
    have hsb : stepBound (X + 1) ≤ 146 * (X + 1) ^ 3 := by
      unfold stepBound
      nlinarith [hE]
    nlinarith [hE]

/-! ### The verifier -/

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Board) q.1).isSome &&
    (bitDecode (α := List ℕ × ℕ × List StepData) q.2).isSome && checkRaw q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hcol := polyDecodable_list polyDecodable_nat
  have hboard := polyDecodable_list hcol
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hstep := polyDecodable_prod hpair (polyDecodable_prod hboard (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list hpair)) (polyDecodable_prod hboard
      (polyDecodable_prod hcol hboard))))
  have hcert := polyDecodable_prod hcol (polyDecodable_prod polyDecodable_nat
    (polyDecodable_list hstep))
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (hboard _ hx) (hcert _ hw))
    (polyCheckRaw hx hw)) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **CLICKOMANIA (SAMEGAME) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem clickomania_mem_NP :
    clickomaniaDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 320 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  rw [clickomaniaDec]
  cases hx : bitDecode (α := Board) x with
  | none => simp [verify, hx]
  | some B₀ =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨Idx, L, St, hv, hlen⟩ := exists_cert hx hw hf
      refine ⟨bitEncode (Idx, L, St), by simpa using hlen, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr hv
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ × ℕ × List StepData) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨Idx, L, St⟩ := cert
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and] at hv
        exact ((checkRaw_iff hx hw).mp hv).sound

end MetaMathlibExt.Complexity.NPComplete.Clickomania
