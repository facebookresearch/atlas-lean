/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to MAXIMUM LENGTH-BOUNDED DISJOINT PATHS

This module proves `satDec_polyManyOneRed_maximumLengthBoundedDisjointPaths`: SAT has a
polynomial-time many-one reduction to MAXIMUM LENGTH-BOUNDED DISJOINT PATHS, the decision problem
`maximumLengthBoundedDisjointPathsDec`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths

open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted
open Cslib.Complexity.Karp

private abbrev Pairs := List (ℕ × ℕ)

/-! ### The instance of a list of conflicts -/

-- The vertices are the two terminals, the hubs and the cells of a grid, by row and column.
private inductive Vtx
  | src
  | snk
  | hub (i : ℕ)
  | cell (r k : ℕ)

-- The rows `3 * v`, `3 * v + 1` and `3 * v + 2` form the triple `v < n`. Row `3 * n + j` belongs to
-- the conflict `cs[j]`, a pair of rows of the triples. Hub `v` is the hub of triple `v` and hub
-- `n + j` that of conflict `j`. The edges join `src` to every hub, the hub of a triple to the first
-- cell of its rows, `snk` to the last cell of every row, and each cell to the next one of its row.
-- For each conflict `j` they also join the cells in column `j + 1` of its two rows to hub `n + j`
-- and to the first cell of row `3 * n + j`.
private def links (n : ℕ) (cs : Pairs) : List (Vtx × Vtx) :=
  (List.range (n + cs.length)).map (fun i => (.src, .hub i)) ++
  ((List.range n).flatMap fun v => (List.range 3).map fun c => (.hub v, .cell (3 * v + c) 0)) ++
  ((List.range (3 * n + cs.length)).map fun r => (.snk, .cell r cs.length)) ++
  ((List.range (3 * n + cs.length)).flatMap fun r =>
    (List.range cs.length).map fun k => (.cell r k, .cell r (k + 1))) ++
  cs.zipIdx.flatMap fun q =>
    [(.hub (n + q.2), .cell q.1.1 (q.2 + 1)), (.hub (n + q.2), .cell q.1.2 (q.2 + 1)),
      (.cell q.1.1 (q.2 + 1), .cell (3 * n + q.2) 0),
      (.cell q.1.2 (q.2 + 1), .cell (3 * n + q.2) 0)]

private def cellNum (n : ℕ) (cs : Pairs) (r k : ℕ) : ℕ :=
  2 + (n + cs.length) + (r * (cs.length + 1) + k)

private def num (n : ℕ) (cs : Pairs) : Vtx → ℕ
  | .src => 0
  | .snk => 1
  | .hub i => 2 + i
  | .cell r k => cellNum n cs r k

private def order (n : ℕ) (cs : Pairs) : ℕ := cellNum n cs (3 * n + cs.length) 0

private def edges (n : ℕ) (cs : Pairs) : Pairs :=
  (links n cs).map fun e => (num n cs e.1, num n cs e.2)

private def inst (n : ℕ) (cs : Pairs) : MaximumLengthBoundedDisjointPathsInstance :=
  (order n cs, edges n cs, 0, 1, n + cs.length, cs.length + 4)

variable {n : ℕ} {cs : Pairs}

-- The edges as a relation (`mem_links`).
private inductive Link (n : ℕ) (cs : Pairs) : Vtx → Vtx → Prop
  | start {i : ℕ} (h : i < n + cs.length) : Link n cs .src (.hub i)
  | fan {v c : ℕ} (hv : v < n) (hc : c < 3) : Link n cs (.hub v) (.cell (3 * v + c) 0)
  | finish {r : ℕ} (h : r < 3 * n + cs.length) : Link n cs .snk (.cell r cs.length)
  | step {r k : ℕ} (hr : r < 3 * n + cs.length) (hk : k < cs.length) :
      Link n cs (.cell r k) (.cell r (k + 1))
  | enter {j r : ℕ} {q : ℕ × ℕ} (h : cs[j]? = some q) (hr : r = q.1 ∨ r = q.2) :
      Link n cs (.hub (n + j)) (.cell r (j + 1))
  | leave {j r : ℕ} {q : ℕ × ℕ} (h : cs[j]? = some q) (hr : r = q.1 ∨ r = q.2) :
      Link n cs (.cell r (j + 1)) (.cell (3 * n + j) 0)

private theorem mem_links {x y : Vtx} : (x, y) ∈ links n cs ↔ Link n cs x y := by
  simp only [links, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    Prod.mk.injEq, List.mem_cons, List.not_mem_nil, or_false, Prod.exists,
    List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ((((⟨i, hi, rfl, rfl⟩ | ⟨v, hv, c, hc, rfl, rfl⟩) | ⟨r, hr, rfl, rfl⟩) |
      ⟨r, hr, k, hk, rfl, rfl⟩) | ⟨u, v, j, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [.start hi, .fan hv hc, .finish hr, .step hr hk, .enter h (.inl rfl),
      .enter h (.inr rfl), .leave h (.inl rfl), .leave h (.inr rfl)]
  · rintro (h | ⟨hv, hc⟩ | h | ⟨hr, hk⟩ | ⟨h, hr⟩ | ⟨h, hr⟩)
    · exact .inl (.inl (.inl (.inl ⟨_, h, rfl, rfl⟩)))
    · exact .inl (.inl (.inl (.inr ⟨_, hv, _, hc, rfl, rfl⟩)))
    · exact .inl (.inl (.inr ⟨_, h, rfl, rfl⟩))
    · exact .inl (.inr ⟨_, hr, _, hk, rfl, rfl⟩)
    all_goals exact .inr ⟨_, _, _, h, by rcases hr with rfl | rfl <;> simp⟩

-- The conflicts are pairs of distinct rows of the triples.
private def Bounded (n : ℕ) (cs : Pairs) : Prop :=
  ∀ q ∈ cs, q.1 < 3 * n ∧ q.2 < 3 * n ∧ q.1 ≠ q.2

-- No conflict consists of two of the chosen rows `3 * v + c v`.
private def Avoids (cs : Pairs) (c : ℕ → Fin 3) : Prop :=
  ∀ q ∈ cs, ¬ (q.1 % 3 = c (q.1 / 3) ∧ q.2 % 3 = c (q.2 / 3))

private theorem nodup_links (hcs : Bounded n cs) : (links n cs).Nodup := by
  have hz : cs.zipIdx.Pairwise fun a b => a.2 ≠ b.2 := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· ≠ ·)), List.zipIdx_map_snd]
    exact List.nodup_range'
  have hq (q) (h : q ∈ cs.zipIdx) : q.1.1 ≠ q.1.2 := by
    rw [List.mem_zipIdx_iff_getElem?] at h
    exact (hcs _ (List.mem_of_getElem? h)).2.2
  simp only [links, List.nodup_append]
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · exact List.nodup_range.map fun a b h => by simpa using h
  · refine List.nodup_flatMap.2 ⟨fun v _ => List.nodup_range.map fun a b h => by simpa using h,
      List.nodup_range.imp fun hne => ?_⟩
    simp only [Function.onFun, List.Disjoint, List.mem_map]
    grind
  · grind
  · exact List.nodup_range.map fun a b h => by simpa using h
  · grind
  · refine List.nodup_flatMap.2 ⟨fun v _ => List.nodup_range.map fun a b h => by simpa using h,
      List.nodup_range.imp fun hne => ?_⟩
    simp only [Function.onFun, List.Disjoint, List.mem_map]
    grind
  · grind
  · refine List.nodup_flatMap.2 ⟨fun q h => by simp [hq q h], hz.imp fun hne => ?_⟩
    simp [Function.onFun, List.Disjoint, hne]
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    rintro _ (((⟨_, -, rfl⟩ | ⟨_, -, _, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, _, -, rfl⟩) _
      ⟨_, -, rfl | rfl | rfl | rfl⟩ <;> simp

/-! ### Numbering the vertices -/

private def Valid (n : ℕ) (cs : Pairs) : Vtx → Prop
  | .src | .snk => True
  | .hub i => i < n + cs.length
  | .cell r k => r < 3 * n + cs.length ∧ k ≤ cs.length

private theorem le_cellNum (r k : ℕ) : 2 + (n + cs.length) ≤ cellNum n cs r k := by
  unfold cellNum
  omega

private theorem cellNum_lt {r r' k k' : ℕ} (hr : r < r') (hk : k ≤ cs.length)
    (hk' : k' ≤ cs.length) : cellNum n cs r k < cellNum n cs r' k' :=
  Nat.add_lt_add_left ((Nat.mul_add_lt_iff_of_lt (Nat.lt_add_one_of_le hk)
    (Nat.lt_add_one_of_le hk')).2 (.inl hr)) _

private theorem cellNum_inj {r r' k k' : ℕ} (hk : k ≤ cs.length) (hk' : k' ≤ cs.length)
    (h : cellNum n cs r k = cellNum n cs r' k') : r = r' ∧ k = k' := by
  rcases lt_trichotomy r r' with hr | rfl | hr
  · exact absurd h (cellNum_lt hr hk hk').ne
  · exact ⟨rfl, by unfold cellNum at h; omega⟩
  · exact absurd h (cellNum_lt hr hk' hk).ne'

private theorem num_inj {x y : Vtx} (hx : Valid n cs x) (hy : Valid n cs y)
    (h : num n cs x = num n cs y) : x = y := by
  cases x <;> cases y <;> grind [num, Valid, le_cellNum, cellNum_inj]

private theorem num_lt {x : Vtx} (hx : Valid n cs x) : num n cs x < order n cs := by
  have := le_cellNum (n := n) (cs := cs) (3 * n + cs.length) 0
  cases x with
  | src | snk | hub => simp only [num, Valid, order] at *; omega
  | cell r k => exact cellNum_lt hx.1 hx.2 (Nat.zero_le _)

private theorem Bounded.of_getElem? (hcs : Bounded n cs) {j r : ℕ} {q : ℕ × ℕ}
    (h : cs[j]? = some q) (hr : r = q.1 ∨ r = q.2) : j < cs.length ∧ r < 3 * n := by
  grind [Bounded]

private theorem Link.valid (hcs : Bounded n cs) {x y : Vtx} (h : Link n cs x y) :
    Valid n cs x ∧ Valid n cs y ∧ num n cs x < num n cs y := by
  cases h with
  | start | fan | finish =>
    simp only [num, Valid, true_and]
    grind [le_cellNum]
  | step =>
    simp only [num, Valid, cellNum]
    omega
  | enter h hr =>
    have := hcs.of_getElem? h hr
    simp only [num, Valid]
    grind [le_cellNum]
  | leave h hr =>
    have := hcs.of_getElem? h hr
    exact ⟨by simp only [Valid]; omega, by simp only [Valid]; omega,
      cellNum_lt (by omega) (by omega) (Nat.zero_le _)⟩

private theorem mem_edges {a b : ℕ} :
    (a, b) ∈ edges n cs ↔ ∃ x y, Link n cs x y ∧ num n cs x = a ∧ num n cs y = b := by
  simp [edges, mem_links]

private theorem wellFormed_inst (hn : 0 < n) (hcs : Bounded n cs) : WellFormed (inst n cs) := by
  have hN : cs.length + 4 ≤ order n cs ∧ n + cs.length ≤ order n cs := by
    have := Nat.mul_le_mul_right (cs.length + 1) (show 1 ≤ 3 * n + cs.length by omega)
    unfold order cellNum
    omega
  have hlt : ∀ e ∈ edges n cs, e.1 < e.2 ∧ e.2 < order n cs := by
    rintro ⟨a, b⟩ he
    obtain ⟨x, y, h, rfl, rfl⟩ := mem_edges.1 he
    obtain ⟨-, hy, hxy⟩ := h.valid hcs
    exact ⟨hxy, num_lt hy⟩
  refine ⟨⟨(nodup_links hcs).map_on ?_, fun e he => ?_⟩, ?_⟩
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    obtain ⟨hx, hy, -⟩ := (mem_links.1 h).valid hcs
    obtain ⟨hx', hy', -⟩ := (mem_links.1 h').valid hcs
    rw [num_inj hx hx' (congrArg Prod.fst he), num_inj hy hy' (congrArg Prod.snd he)]
  · have h1 := hlt e he
    exact ⟨h1.1.trans h1.2, h1.2, h1.1.ne, fun h => (hlt _ h).1.not_gt h1.1⟩
  · simp only [inst]
    omega

/-! ### Disjoint short paths from a choice of rows -/

private abbrev graph (n : ℕ) (cs : Pairs) : SimpleGraph (Fin (order n cs)) :=
  edgeGraph (order n cs) (edges n cs)

private theorem Link.adj (hcs : Bounded n cs) {x y : Vtx} (h : Link n cs x y)
    {u v : Fin (order n cs)} (hu : u.val = num n cs x) (hv : v.val = num n cs y) :
    (graph n cs).Adj u v := by
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, .inl (mem_edges.2 ⟨x, y, h, hu.symm, hv.symm⟩)⟩
  rintro rfl
  have := (h.valid hcs).2.2
  omega

-- A path through the vertices `x 0, …, x l` and then `snk`.
private theorem exists_path (hcs : Bounded n cs) {x : ℕ → Vtx} {l : ℕ} (h0 : x 0 = .src)
    (hx : ∀ i < l, Link n cs (x i) (x (i + 1))) (hl : Link n cs .snk (x l)) {hs : 0 < order n cs}
    {ht : 1 < order n cs} : ∃ p : (graph n cs).Path ⟨0, hs⟩ ⟨1, ht⟩, p.val.length = l + 1 ∧
      ∀ w, w ∈ p.val.support ↔ w = ⟨1, ht⟩ ∨ ∃ i ≤ l, w.val = num n cs (x i) := by
  have key (k : ℕ) (hk : k ≤ l) : ∃ (v : Fin (order n cs)) (p : (graph n cs).Path ⟨0, hs⟩ v),
      v.val = num n cs (x k) ∧ p.val.length = k ∧ (∀ w ∈ p.val.support, w ≤ v) ∧
      ∀ w, w ∈ p.val.support ↔ ∃ i ≤ k, w.val = num n cs (x i) := by
    induction k with
    | zero => exact ⟨_, .nil, by simp [h0, num], rfl, by simp, by simp [h0, num, Fin.ext_iff]⟩
    | succ k ih =>
      obtain ⟨v, p, hv, hp, hle, hsup⟩ := ih (by omega)
      have hk := hx k (by omega)
      obtain ⟨-, hval, hlt⟩ := hk.valid hcs
      rw [← hv] at hlt
      refine ⟨⟨_, num_lt hval⟩, ⟨p.val.concat (hk.adj hcs hv rfl), (SimpleGraph.Walk.isPath_concat
        _).2 ⟨p.property, fun h => (hle _ h).not_gt hlt⟩⟩, rfl, by simp [hp], fun w hw => ?_,
        fun w => ?_⟩
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        obtain hw | rfl := hw
        · exact (hle w hw).trans hlt.le
        · exact le_rfl
      · simp [SimpleGraph.Walk.support_concat, hsup, Nat.le_succ_iff, or_and_right, exists_or,
          Fin.ext_iff]
  obtain ⟨v, p, hv, hp, -, hsup⟩ := key l le_rfl
  refine ⟨⟨p.val.concat (hl.adj hcs rfl hv).symm, (SimpleGraph.Walk.isPath_concat _).2
    ⟨p.property, fun h => ?_⟩⟩, by simp [hp], fun w => ?_⟩
  · obtain ⟨_ | i, hi, h⟩ := (hsup _).1 h
    · simp [h0, num] at h
    · have hi := hx i hi
      rw [← num_inj (x := .snk) trivial (hi.valid hcs).2.1 h] at hi
      generalize x i = y at hi
      cases hi
  · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hsup, or_comm]

-- The index of the path that uses a vertex for the choice `c`.
private def own (n : ℕ) (c : ℕ → Fin 3) : Vtx → ℕ
  | .src | .snk => 0
  | .hub i => i
  | .cell r k =>
    if r < 3 * n then if r % 3 = c (r / 3) then r / 3 else n + (k - 1) else n + (r - 3 * n)

private theorem exists_seq (hcs : Bounded n cs) {c : ℕ → Fin 3} (h : Avoids cs c) {i : ℕ}
    (hi : i < n + cs.length) : ∃ (x : ℕ → Vtx) (l : ℕ), 1 ≤ l ∧ l ≤ cs.length + 3 ∧
      x 0 = .src ∧ x 1 = .hub i ∧ (∀ k < l, Link n cs (x k) (x (k + 1))) ∧ Link n cs .snk (x l) ∧
      ∀ k, 1 ≤ k → own n c (x k) = i := by
  by_cases hin : i < n
  · refine ⟨fun
        | 0 => .src
        | 1 => .hub i
        | k + 2 => .cell (3 * i + c i) k,
      cs.length + 2, by omega, by omega, rfl, rfl, ?_, .finish (by omega), ?_⟩
    · rintro (_ | _ | k) hk
      exacts [.start hi, .fan hin (c i).isLt, .step (by omega) (by omega)]
    · rintro (_ | _ | k) h1
      · omega
      · rfl
      · simp only [own, show (3 * i + (c i).val) / 3 = i by omega]
        split_ifs <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
    have hget : cs[j]? = some cs[j] := List.getElem?_eq_getElem (by omega)
    obtain ⟨r, hr, hrc⟩ : ∃ r, (r = cs[j].1 ∨ r = cs[j].2) ∧ r % 3 ≠ c (r / 3) := by
      have := h cs[j] (List.getElem_mem _)
      by_cases h1 : cs[j].1 % 3 = c (cs[j].1 / 3)
      · exact ⟨_, .inr rfl, fun h2 => this ⟨h1, h2⟩⟩
      · exact ⟨_, .inl rfl, h1⟩
    have hrn := (hcs.of_getElem? hget hr).2
    refine ⟨fun
        | 0 => .src
        | 1 => .hub (n + j)
        | 2 => .cell r (j + 1)
        | k + 3 => .cell (3 * n + j) k,
      cs.length + 3, by omega, by omega, rfl, rfl, ?_, .finish (by omega), ?_⟩
    · rintro (_ | _ | _ | k) hk
      exacts [.start hi, .enter hget hr, .leave hget hr, .step (by omega) (by omega)]
    · rintro (_ | _ | _ | k) h1
      · omega
      · rfl
      · simp only [own, hrn, hrc, ↓reduceIte]
        omega
      · simp only [own]
        split_ifs <;> omega

private theorem feasible_of_avoids (hcs : Bounded n cs) {c : ℕ → Fin 3} (h : Avoids cs c) :
    MaximumLengthBoundedDisjointPathsFeasible (inst n cs) := by
  have hN := le_cellNum (n := n) (cs := cs) (3 * n + cs.length) 0
  have hs : 0 < order n cs := by unfold order; omega
  have ht : 1 < order n cs := by unfold order; omega
  have key (i : Fin (n + cs.length)) : ∃ p : (graph n cs).Path ⟨0, hs⟩ ⟨1, ht⟩,
      p.val.length ≤ cs.length + 4 ∧ (∃ w ∈ p.val.support, w.val = 2 + i) ∧
      ∀ w ∈ p.val.support, w = ⟨0, hs⟩ ∨ w = ⟨1, ht⟩ ∨
        ∃ x, Valid n cs x ∧ w.val = num n cs x ∧ own n c x = i := by
    obtain ⟨x, l, h1, hl, h0, hx1, hlink, hlast, hown⟩ := exists_seq hcs h i.isLt
    obtain ⟨p, hp, hsup⟩ := exists_path hcs h0 hlink hlast (hs := hs) (ht := ht)
    refine ⟨p, by omega, ⟨⟨2 + i, by unfold order; omega⟩,
      (hsup _).2 (.inr ⟨1, h1, by simp [hx1, num]⟩), rfl⟩, fun w hw => ?_⟩
    obtain h | ⟨_ | k, hk, hwk⟩ := (hsup w).1 hw
    · exact .inr (.inl h)
    · exact .inl (Fin.ext (by simp [hwk, h0, num]))
    · exact .inr (.inr ⟨_, ((hlink k hk).valid hcs).2.1, hwk, hown _ (by omega)⟩)
  choose p hlen hmem hsup using key
  have hdisj (i j : Fin (n + cs.length)) (hij : i ≠ j) (w) (hi : w ∈ (p i).val.support)
      (hj : w ∈ (p j).val.support) : w = ⟨0, hs⟩ ∨ w = ⟨1, ht⟩ := by
    obtain h | h | ⟨x, hx, hwx, hox⟩ := hsup i w hi
    · exact .inl h
    · exact .inr h
    obtain h | h | ⟨y, hy, hwy, hoy⟩ := hsup j w hj
    · exact .inl h
    · exact .inr h
    obtain rfl := num_inj hx hy (hwx.symm.trans hwy)
    exact absurd (Fin.ext (hox.symm.trans hoy)) hij
  refine ⟨hs, ht, p, fun i j hij => ?_, hdisj, hlen⟩
  by_contra hne
  obtain ⟨w, hw, hwi⟩ := hmem i
  have := hdisj i j hne w hw (hij ▸ hw)
  simp only [Fin.ext_iff] at this
  omega

/-! ### A choice of rows from disjoint short paths -/

-- A lower bound for the number of edges on a walk to `snk` that avoids `src`.
private def pot (n : ℕ) (cs : Pairs) : Vtx → ℕ
  | .src | .snk => 0
  | .hub i => cs.length + 2 - (i + 1 - n)
  | .cell r k => cs.length + 1 - (r - 3 * n) - k

private theorem Link.pot_le (hcs : Bounded n cs) {x y : Vtx} (h : Link n cs x y) (hx : x ≠ .src) :
    pot n cs x ≤ pot n cs y + 1 ∧ pot n cs y ≤ pot n cs x + 1 := by
  cases h with
  | start => exact absurd rfl hx
  | fan | finish | step => simp only [pot]; omega
  | enter h hr | leave h hr =>
    have := hcs.of_getElem? h hr
    simp only [pot]
    omega

private theorem exists_link (hcs : Bounded n cs) {u v : Fin (order n cs)}
    (h : (graph n cs).Adj u v) {x : Vtx} (hx : Valid n cs x) (hu : u.val = num n cs x) :
    ∃ y, Valid n cs y ∧ v.val = num n cs y ∧ (Link n cs x y ∨ Link n cs y x) := by
  obtain h | h := ((SimpleGraph.fromRel_adj _ _ _).1 h).2
  · obtain ⟨x', y, hl, h1, h2⟩ := mem_edges.1 h
    obtain rfl := num_inj hx (hl.valid hcs).1 (hu.symm.trans h1.symm)
    exact ⟨y, (hl.valid hcs).2.1, h2.symm, .inl hl⟩
  · obtain ⟨y, x', hl, h1, h2⟩ := mem_edges.1 h
    obtain rfl := num_inj hx (hl.valid hcs).2.1 (hu.symm.trans h2.symm)
    exact ⟨y, (hl.valid hcs).1, h1.symm, .inr hl⟩

section Backward

variable {hs : 0 < order n cs} {ht : 1 < order n cs} {p : (graph n cs).Walk ⟨0, hs⟩ ⟨1, ht⟩}
  {i : ℕ} {x : Vtx}

private theorem ne_src (hp : p.IsPath) (h1 : 1 ≤ i) (hi : i ≤ p.length)
    (h : (p.getVert i).val = num n cs x) : x ≠ .src := by
  rintro rfl
  have := (hp.getVert_eq_start_iff hi).1 (Fin.ext h)
  omega

private theorem pot_add_le (hcs : Bounded n cs) (hp : p.IsPath) (h1 : 1 ≤ i) (hi : i ≤ p.length)
    (hx : Valid n cs x) (h : (p.getVert i).val = num n cs x) : pot n cs x + i ≤ p.length := by
  induction hd : p.length - i generalizing i x with
  | zero =>
    obtain rfl : i = p.length := by omega
    rw [p.getVert_length] at h
    obtain rfl : x = .snk := num_inj hx trivial h.symm
    simp [pot]
  | succ d ih =>
    obtain ⟨y, hy, hy', hl⟩ := exists_link hcs (p.adj_getVert_succ (by omega)) hx h
    have := ih (i := i + 1) (by omega) (by omega) hy hy' (by omega)
    obtain hl | hl := hl
    · have := hl.pot_le hcs (ne_src hp h1 hi h)
      omega
    · have := hl.pot_le hcs (ne_src hp (by omega) (by omega) hy')
      omega

private theorem step (hcs : Bounded n cs) (hp : p.IsPath) (hi : i ≤ p.length)
    (h : (p.getVert i).val = num n cs x) (hx : Valid n cs x) (hxt : x ≠ .snk) :
    i < p.length ∧ ∃ y, (p.getVert (i + 1)).val = num n cs y ∧ y ≠ .src ∧
      pot n cs y + (i + 1) ≤ p.length ∧ (Link n cs x y ∨ Link n cs y x) := by
  have hlt : i < p.length := by
    refine lt_of_le_of_ne hi ?_
    rintro rfl
    rw [p.getVert_length] at h
    exact hxt (num_inj hx trivial h.symm)
  obtain ⟨y, hy, hy', hl⟩ := exists_link hcs (p.adj_getVert_succ hlt) hx h
  exact ⟨hlt, y, hy', ne_src hp (by omega) hlt hy', pot_add_le hcs hp (by omega) hlt hy hy', hl⟩

-- The slack of the length bound does not let a path leave a row of a triple.
private theorem row_step (hcs : Bounded n cs) (hp : p.IsPath) (hlen : p.length ≤ cs.length + 4)
    {r k : ℕ} (hr : r < 3 * n) (hk : k < cs.length) (hi : k + 2 ≤ p.length)
    (h : (p.getVert (k + 2)).val = num n cs (.cell r k)) :
    k + 3 ≤ p.length ∧ (p.getVert (k + 3)).val = num n cs (.cell r (k + 1)) := by
  obtain ⟨hlt, y, hy, -, hpot, hl⟩ := step hcs hp hi h (by simp only [Valid]; omega) nofun
  refine ⟨hlt, ?_⟩
  obtain hl | hl := hl
  · cases hl with
    | step => exact hy
    | leave => simp only [pot] at hpot; omega
  · cases hl with
    | fan | step | enter => simp only [pot] at hpot; omega
    | finish | leave => omega

private theorem row_of_path (hcs : Bounded n cs) (hp : p.IsPath) (hlen : p.length ≤ cs.length + 4)
    {v : ℕ} (hv : v < n) (hl : 1 ≤ p.length) (h1 : (p.getVert 1).val = num n cs (.hub v)) :
    ∃ c : Fin 3, ∀ k ≤ cs.length, ∃ i, (p.getVert i).val = num n cs (.cell (3 * v + c) k) := by
  obtain ⟨hlt, y, hy, hy0, -, hl⟩ := step hcs hp hl h1 (by simp only [Valid]; omega) nofun
  obtain hl | hl := hl
  · cases hl with
    | @fan _ c _ hc =>
      have key (k : ℕ) (hk : k ≤ cs.length) : k + 2 ≤ p.length ∧
          (p.getVert (k + 2)).val = num n cs (.cell (3 * v + c) k) := by
        induction k with
        | zero => exact ⟨hlt, hy⟩
        | succ k ih => exact row_step hcs hp hlen (by omega) hk (ih (by omega)).1 (ih (by omega)).2
      exact ⟨⟨c, hc⟩, fun k hk => ⟨_, (key k hk).2⟩⟩
    | enter => omega
  · cases hl with
    | start => exact absurd rfl hy0

private theorem conflict_of_path (hcs : Bounded n cs) (hp : p.IsPath) {j : ℕ}
    (hj : j < cs.length) (hij : i = n + j) (hl : 1 ≤ p.length)
    (h1 : (p.getVert 1).val = num n cs (.hub i)) :
    ∃ r, (r = cs[j].1 ∨ r = cs[j].2) ∧ ∃ i, (p.getVert i).val = num n cs (.cell r (j + 1)) := by
  obtain ⟨-, y, hy, hy0, -, hl⟩ := step hcs hp hl h1 (by simp only [Valid]; omega) nofun
  obtain hl | hl := hl
  · cases hl with
    | fan => omega
    | @enter j' r q h hr =>
      obtain rfl : j' = j := by omega
      obtain rfl : cs[j'] = q := by simpa [List.getElem?_eq_getElem hj] using h
      exact ⟨r, hr, _, hy⟩
  · cases hl with
    | start => exact absurd rfl hy0

end Backward

private theorem exists_avoids_of_feasible (hcs : Bounded n cs)
    (h : MaximumLengthBoundedDisjointPathsFeasible (inst n cs)) : ∃ c, Avoids cs c := by
  obtain ⟨hs, ht, p, -, hdisj, hlen⟩ : ∃ (hs : 0 < order n cs) (ht : 1 < order n cs)
      (p : Fin (n + cs.length) → (graph n cs).Path ⟨0, hs⟩ ⟨1, ht⟩), Function.Injective p ∧
        IsInternallyVertexDisjointSTPaths p ∧ ∀ i, (p i).val.length ≤ cs.length + 4 := h
  -- Two different paths share no hub and no cell.
  have hinj {i j : Fin (n + cs.length)} {k l : ℕ} {x : Vtx} (hx : 1 < num n cs x)
      (hk : ((p i).val.getVert k).val = num n cs x) (hl : ((p j).val.getVert l).val = num n cs x) :
      i = j := by
    by_contra hij
    have := hdisj i j hij _ ((p i).val.getVert_mem_support k)
      (Fin.ext (hk.trans hl.symm) ▸ (p j).val.getVert_mem_support l)
    simp only [Fin.ext_iff] at this
    omega
  have hfirst (i : Fin (n + cs.length)) : ∃ j : Fin (n + cs.length), 1 ≤ (p i).val.length ∧
      ((p i).val.getVert 1).val = num n cs (.hub j) := by
    obtain ⟨hl, y, hy, -, -, h | h⟩ := step hcs (p i).property (Nat.zero_le _) (x := .src)
      (by simp [num]) trivial nofun
    · cases h with
      | start h => exact ⟨⟨_, h⟩, hl, hy⟩
    · cases h
  choose σ hσl hσ using hfirst
  have hσs : Function.Surjective σ := Finite.injective_iff_surjective.1 fun i j hij =>
    hinj (by simp only [num]; omega) (hσ i) (hij ▸ hσ j)
  have hrow (v : ℕ) : ∃ c : Fin 3, v < n → ∃ i, (σ i).val = v ∧ ∀ k ≤ cs.length,
      ∃ l, ((p i).val.getVert l).val = num n cs (.cell (3 * v + c) k) := by
    by_cases hv : v < n
    · obtain ⟨i, hi⟩ := hσs ⟨v, by omega⟩
      have hi : (σ i).val = v := congrArg Fin.val hi
      obtain ⟨c, h⟩ := row_of_path hcs (p i).property (hlen i) hv (hσl i) (by rw [hσ, hi])
      exact ⟨c, fun _ => ⟨i, hi, h⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using hrow
  refine ⟨c, fun q hq hch => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
  obtain ⟨i, hi⟩ := hσs ⟨n + j, by omega⟩
  have hi : (σ i).val = n + j := congrArg Fin.val hi
  obtain ⟨r, hr, l, hl⟩ := conflict_of_path hcs (p i).property hj hi (hσl i) (hσ i)
  have hrn := (hcs.of_getElem? (List.getElem?_eq_getElem hj) hr).2
  have hrc : r % 3 = c (r / 3) := by
    rcases hr with rfl | rfl
    exacts [hch.1, hch.2]
  obtain ⟨i', hi', hk⟩ := hc (r / 3) (by omega)
  obtain ⟨l', hl'⟩ := hk (j + 1) hj
  rw [← hrc, Nat.div_add_mod] at hl'
  have hge := le_cellNum (n := n) (cs := cs) r (j + 1)
  obtain rfl := hinj (by simp only [num]; omega) hl hl'
  omega

private theorem feasible_inst_iff (hcs : Bounded n cs) :
    MaximumLengthBoundedDisjointPathsFeasible (inst n cs) ↔ ∃ c, Avoids cs c :=
  ⟨exists_avoids_of_feasible hcs, fun ⟨_, h⟩ => feasible_of_avoids hcs h⟩

/-! ### Colorings and choices of rows -/

-- Row `3 * v + k` stands for giving vertex `v` the color `k`.
private def conflicts (es : Pairs) : Pairs :=
  es.flatMap fun e => (List.range 3).map fun k => (3 * e.1 + k, 3 * e.2 + k)

private theorem mem_conflicts {es : Pairs} {q : ℕ × ℕ} :
    q ∈ conflicts es ↔ ∃ e ∈ es, ∃ k < 3, (3 * e.1 + k, 3 * e.2 + k) = q := by
  simp [conflicts]

private theorem bounded_conflicts {es : Pairs} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Bounded n (conflicts es) := by
  intro q hq
  obtain ⟨e, he, k, hk, rfl⟩ := mem_conflicts.1 hq
  have := hb e he
  dsimp only
  omega

private theorem colProper_iff {es : Pairs} {c : ℕ → Fin 3} :
    ColProper c es ↔ Avoids (conflicts es) c := by
  have hdiv (v k : ℕ) (hk : k < 3) : (3 * v + k) / 3 = v ∧ (3 * v + k) % 3 = k := by omega
  constructor
  · intro h q hq hc
    obtain ⟨e, he, k, hk, rfl⟩ := mem_conflicts.1 hq
    simp only [hdiv _ k hk] at hc
    exact h e he (Fin.ext (hc.1.symm.trans hc.2))
  · intro h e he hc
    refine h _ (mem_conflicts.2 ⟨e, he, c e.2, (c e.2).isLt, rfl⟩) ?_
    simp only [hdiv _ _ (c e.2).isLt, hc, and_self]

/-! ### Polynomial time on canonical encodings -/

open Cslib.Complexity.PolynomialEncoding
open PolyRaw (pair fst snd snd_fst snd_snd natAdd natMul const cons singleton listMap listFlatMap)
open BitstringEncoding (bitEncode bitDecode_bitEncode)
open BinaryCsp (BinaryCspInstance)

-- The number of triples is the length of the first list.
private abbrev Source := List (List ℕ) × Pairs

private theorem polyCount : PolyRaw fun s : Source => s.1.length := fst.comp PolyRaw.length

private theorem polySize : PolyRaw fun s : Source => s.2.length := snd.comp PolyRaw.length

private theorem polyRows : PolyRaw fun s : Source => 3 * s.1.length + s.2.length :=
  natAdd (natMul (const 3) polyCount) polySize

private theorem polyCellNum {α : Type} [BitstringEncoding α] {s : α → Source} {r k : α → ℕ}
    (hs : PolyRaw s) (hr : PolyRaw r) (hk : PolyRaw k) :
    PolyRaw fun a => cellNum (s a).1.length (s a).2 (r a) (k a) :=
  natAdd (natAdd (const 2) (natAdd (hs.comp polyCount) (hs.comp polySize)))
    (natAdd (natMul hr (natAdd (hs.comp polySize) (const 1))) hk)

private theorem polyRange {g : Source → ℕ} (hg : PolyRaw g)
    (h : ∀ s, g s ≤ 3 * s.1.length + s.2.length) : PolyRaw fun s => List.range (g s) := by
  refine PolyRaw.range hg (Polynomial.C 3 * Polynomial.X) fun s => ?_
  have h1 := PolyRaw.length_le_encode_list s.1
  have h2 := PolyRaw.length_le_encode_list s.2
  have := h s
  simp only [PolyRaw.encode_prod, List.length_append, BitstringEncoding.length_delimit,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private theorem polyEdges : PolyRaw fun s : Source => edges s.1.length s.2 := by
  simp only [edges, links, List.map_append, List.map_flatMap, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, num]
  have hR := polyRange polyRows fun _ => le_rfl
  have hj := (snd (α := Source) (β := (ℕ × ℕ) × ℕ)).comp snd
  have hu := (snd (α := Source) (β := (ℕ × ℕ) × ℕ)).comp (fst.comp fst)
  have hv := (snd (α := Source) (β := (ℕ × ℕ) × ℕ)).comp (fst.comp snd)
  have hh := natAdd (const 2) (natAdd ((fst (α := Source) (β := (ℕ × ℕ) × ℕ)).comp polyCount) hj)
  have hcu := polyCellNum fst hu (natAdd hj (const 1))
  have hcv := polyCellNum fst hv (natAdd hj (const 1))
  have hx := polyCellNum fst (natAdd (natMul (const 3) (fst.comp polyCount)) hj) (const 0)
  refine PolyRaw.append (PolyRaw.append (PolyRaw.append (PolyRaw.append ?_ ?_) ?_) ?_) ?_
  · exact listMap (polyRange (natAdd polyCount polySize) fun _ => by omega)
      (pair (const 0) (natAdd (const 2) snd))
  · exact listFlatMap (polyRange polyCount fun _ => by omega) (listMap (const (List.range 3))
      (pair (natAdd (const 2) (fst.comp snd)) (polyCellNum (fst.comp fst)
        (natAdd (natMul (const 3) (fst.comp snd)) snd) (const 0))))
  · exact listMap hR (pair (const 1) (polyCellNum fst snd (fst.comp polySize)))
  · exact listFlatMap hR (listMap (fst.comp (polyRange polySize fun _ => by omega))
      (pair (polyCellNum (fst.comp fst) (fst.comp snd) snd)
        (polyCellNum (fst.comp fst) (fst.comp snd) (natAdd snd (const 1)))))
  · exact PolyRaw.listFlatMapIdx snd
      (cons (pair hh hcu) (cons (pair hh hcv) (cons (pair hcu hx) (singleton (pair hcv hx)))))

private theorem polyInst : PolyRaw fun s : Source => inst s.1.length s.2 :=
  pair (polyCellNum PolyRaw.id polyRows (const 0)) (pair polyEdges (pair (const 0) (pair (const 1)
    (pair (natAdd polyCount polySize) (natAdd polySize (const 4))))))

private theorem polyConflicts : PolyRaw conflicts :=
  listFlatMap PolyRaw.id (listMap (const (List.range 3))
    (pair (natAdd (natMul (const 3) (fst.comp snd_fst)) snd)
      (natAdd (natMul (const 3) (fst.comp snd_snd)) snd)))

private def ofCsp (i : BinaryCspInstance) : MaximumLengthBoundedDisjointPathsInstance :=
  inst i.1.length (conflicts (i.2.map fun q => (q.1, q.2.1)))

private theorem polyOfCsp : PolyRaw ofCsp := by
  have h : PolyRaw fun i : BinaryCspInstance => i.2.map fun q => (q.1, q.2.1) :=
    listMap snd (pair (snd.comp fst) (snd.comp snd_fst))
  exact (pair fst (h.comp polyConflicts)).comp polyInst

private theorem correct_on_graph {es : Pairs} (hn : 0 < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : col3Dec (encodeE n es) =
      maximumLengthBoundedDisjointPathsDec (bitEncode (ofCsp (cspOfGraph n es))) := by
  have hs : ofCsp (cspOfGraph n es) = inst n (conflicts es) := by
    simp [ofCsp, cspOfGraph, Function.comp_def]
  have hc := bounded_conflicts hb
  rw [hs, Bool.eq_iff_iff, col3Dec_encodeE_eq_true,
    and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, colorable_iff_exists_colProper hb,
    exists_congr fun _ => colProper_iff, ← feasible_inst_iff hc]
  simp only [maximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_inst hn hc, true_and]

/-- **SAT reduces to MAXIMUM LENGTH-BOUNDED DISJOINT PATHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND41]; Itai, Perl, and Shiloach
(1982). -/
public theorem satDec_polyManyOneRed_maximumLengthBoundedDisjointPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumLengthBoundedDisjointPathsDec := by
  obtain ⟨F, hF, hFe⟩ := polyOfCsp
  refine ⟨F ∘ reduceCsp ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_reduceCsp).comp hF, fun x => ?_⟩
  have key {n : ℕ} {es : Pairs} (hn : 0 < n) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
      (hx : reduceCol x = encodeE n es) : Cslib.CookLevin.satDec x =
        maximumLengthBoundedDisjointPathsDec ((F ∘ reduceCsp ∘ reduceCol) x) := by
    simp only [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, reduceCsp, decodeE_encodeE,
      hFe, correct_on_graph hn hb]
  cases hd : Cslib.CookLevin.decodeCNF x with
  | none =>
    exact key (n := 4) (es := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) (by decide)
      (by decide) (by simp only [reduceCol, hd, noCol])
  | some φ =>
    have hg := colGood_colSt φ
    exact key (by have := hg.three_le; omega) (fun e he => hg.em_lt e (List.mem_reverse.1 he))
      (by simp only [reduceCol, hd, toCol])

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
