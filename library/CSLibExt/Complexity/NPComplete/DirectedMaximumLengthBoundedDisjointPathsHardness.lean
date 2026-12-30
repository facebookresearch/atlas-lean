/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND41] MAXIMUM
LENGTH-BOUNDED DISJOINT PATHS, p. 217, comment ("The same results hold if G is a directed
graph and the paths must be directed paths");
A. Itai, Y. Perl, and Y. Shiloach, "The complexity of finding maximum disjoint
paths with length constraints", Networks 12 (1982), 277-286,
doi:10.1002/net.3230120306.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing

/-!
# DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS is NP-complete

INSTANCE: a directed graph `G = (V, A)`, specified vertices `s` and `t`, and positive integers
`J, K ≤ |V|`. QUESTION: does `G` contain `J` or more mutually vertex-disjoint directed paths
from `s` to `t`, none involving more than `K` arcs?

This is MAXIMUM LENGTH-BOUNDED DISJOINT PATHS ([ND41],
`WantedExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsWanted`) for directed graphs
and directed paths. The vertices are `0, ..., n - 1` and the arcs are a list of ordered pairs
without repetitions or self-loops; `s` and `t` are distinct, as in Itai, Perl, and Shiloach
("a graph G with two distinct vertices s and t"). A directed path from `s` to `t` is
`IsDirectedPath` from `CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsDefs`:
a list of pairwise distinct vertices that starts at `s`, ends at `t`, and has an arc from each
vertex to the next. Its number of arcs is one less than the length of the list. Mutually
vertex-disjoint paths from `s` to `t` share no vertex other than `s` and `t`. The family is
indexed by `Fin J` and required to be injective, so it consists of `J` different paths; without
that, the single path along an arc `(s, t)` could be repeated `J` times, since it has no inner
vertex. "`J` or more" paths is the same as `J` paths, because a subfamily of a disjoint family
is disjoint.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPathsMemNP`.
This module states the remaining polynomial-time many-one reduction
`Cslib.Complexity.PolyManyOneRed` from SAT (`Cslib.CookLevin.satDec`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths

open DirectedTwoDisjointConnectingPaths (IsDirectedPath)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyDecode polyEncode)

/-! ### The instance

The input is a graph on the vertices `i < n` whose edges `j < m` join `a j` to `b j`. -/

-- Vertex `0` is `s` and vertex `1` is `t`. The others form an array: `node r k` is the entry in
-- row `r` and column `k`.
private def node (r k : ℕ) : ℕ := Nat.pair r k + 2

-- The arcs go
-- * from `s` to the entries `x < n + 3 * m` of column `0`: entry `i < n` stands for vertex `i`, and
--   entry `n + 3 * j + c` for edge `j` and color `c < 3`;
-- * from the entry of vertex `i` to column `1` of its three rows `3 * i + c`;
-- * from the entry of edge `j` and color `c` to column `j + 2` of the row for `c` of each end of
--   the edge, and from there to column `1` of the row `3 * (n + j) + c` of `j` and `c`;
-- * along each row from column `1` to column `m + 1`, and from there to `t`.
private def arcs (n m : ℕ) (a b : ℕ → ℕ) : List (ℕ × ℕ) :=
  ((List.range (n + 3 * m)).flatMap fun x => [(0, node x 0)]) ++
  ((List.range n).flatMap fun i => (List.range 3).flatMap fun c =>
    [(node i 0, node (3 * i + c) 1)]) ++
  ((List.range m).flatMap fun j => (List.range 3).flatMap fun c => [a j, b j].flatMap fun w =>
    [(node (n + 3 * j + c) 0, node (3 * w + c) (j + 2)),
      (node (3 * w + c) (j + 2), node (3 * (n + j) + c) 1)]) ++
  ((List.range (3 * (n + m))).flatMap fun r =>
    [(node r (m + 1), 1)] ++ (List.range m).flatMap fun k => [(node r (k + 1), node r (k + 2))])

-- A strict bound on the rows and the columns.
private def side (n m : ℕ) : ℕ := 3 * (n + m) + m + 2

private def inst (n m : ℕ) (a b : ℕ → ℕ) : DirectedMaximumLengthBoundedDisjointPathsInstance :=
  (side n m * side n m + 2, arcs n m a b, 0, 1, n + 3 * m, m + 4)

variable {n m : ℕ} {a b : ℕ → ℕ}

private theorem node_inj {r k r' k' : ℕ} : node r k = node r' k' ↔ r = r' ∧ k = k' := by
  simp [node, Nat.pair_eq_pair]

private theorem node_ne (r k : ℕ) : node r k ≠ 0 ∧ node r k ≠ 1 := by unfold node; omega

private theorem eq_node {p r k : ℕ} :
    p = node r k ↔ 2 ≤ p ∧ (p - 2).unpair.1 = r ∧ (p - 2).unpair.2 = k := by
  constructor
  · rintro rfl; simp [node]
  · rintro ⟨h, rfl, rfl⟩; simp only [node, Nat.pair_unpair]; omega

private theorem node_lt {r k l : ℕ} (hr : r < l) (hk : k < l) : node r k < l * l + 2 := by
  have h := Nat.pair_lt_max_add_one_sq r k
  have h' : (max r k + 1) ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [pow_two l] at h'
  unfold node
  omega

private theorem mem_arcs {p q : ℕ} : (p, q) ∈ arcs n m a b ↔
    (∃ x < n + 3 * m, p = 0 ∧ q = node x 0) ∨
    (∃ i < n, ∃ c < 3, p = node i 0 ∧ q = node (3 * i + c) 1) ∨
    (∃ j < m, ∃ c < 3, ∃ w, (w = a j ∨ w = b j) ∧
      (p = node (n + 3 * j + c) 0 ∧ q = node (3 * w + c) (j + 2) ∨
        p = node (3 * w + c) (j + 2) ∧ q = node (3 * (n + j) + c) 1)) ∨
    ∃ r < 3 * (n + m), p = node r (m + 1) ∧ q = 1 ∨
      ∃ k < m, p = node r (k + 1) ∧ q = node r (k + 2) := by
  simp only [arcs, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, or_assoc]

private theorem arcs_nodup (h : ∀ j < m, a j < n ∧ b j < n ∧ a j ≠ b j) :
    (arcs n m a b).Nodup := by
  have range {l : ℕ} {f : ℕ → List (ℕ × ℕ)} (hf : ∀ i < l, (f i).Nodup)
      (hd : ∀ i i' p q, (p, q) ∈ f i → (p, q) ∈ f i' → i = i') :
      ((List.range l).flatMap f).Nodup :=
    List.nodup_flatMap.mpr ⟨fun i hi => hf i (List.mem_range.mp hi),
      List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hne => List.disjoint_left.mpr
        fun e he he' => hne (hd i i' e.1 e.2 he he')⟩
  have disj {l l' : List (ℕ × ℕ)} (hd : ∀ p q, (p, q) ∈ l → (p, q) ∈ l' → False) :
      l.Disjoint l' :=
    List.disjoint_left.mpr fun e he he' => hd e.1 e.2 he he'
  have ends {j c : ℕ} (hj : j < m) : ([a j, b j].flatMap fun w =>
      [(node (n + 3 * j + c) 0, node (3 * w + c) (j + 2)),
        (node (3 * w + c) (j + 2), node (3 * (n + j) + c) 1)]).Nodup := by
    have := (h j hj).2.2
    simp [node_inj]
    omega
  unfold arcs
  refine List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨List.nodup_append'.mpr
    ⟨range (by simp) ?_, range (fun i _ => range (by simp) ?_) ?_, disj ?_⟩,
      range (fun j hj => range (fun c _ => ends hj) ?_) ?_, disj ?_⟩,
      range (fun r _ => List.nodup_cons.mpr ⟨by simp [node], range (by simp) ?_⟩) ?_, disj ?_⟩
  all_goals simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, eq_node]
  · omega
  · omega
  · rintro i i' p q ⟨c, hc, h⟩ ⟨c', hc', h'⟩; omega
  · rintro p q ⟨x, hx, h⟩ ⟨i, hi, c, hc, h'⟩; omega
  · omega
  · rintro j j' p q ⟨c, hc, h⟩ ⟨c', hc', h'⟩; omega
  · rintro p q (⟨x, hx, h⟩ | ⟨i, hi, c, hc, h⟩) ⟨j, hj, c', hc', h'⟩ <;> omega
  · omega
  · rintro r r' p q (h | ⟨k, hk, h⟩) (h' | ⟨k', hk', h'⟩) <;> omega
  · rintro p q ((⟨x, hx, h⟩ | ⟨i, hi, c, hc, h⟩) | ⟨j, hj, c, hc, h⟩)
      ⟨r, hr, h' | ⟨k, hk, h'⟩⟩ <;> omega

private theorem inst_wellFormed (hn : 0 < n) (h : ∀ j < m, a j < n ∧ b j < n ∧ a j ≠ b j) :
    WellFormed (inst n m a b) := by
  have hl : side n m = 3 * (n + m) + m + 2 := rfl
  have h2 : 2 * side n m ≤ side n m * side n m := Nat.mul_le_mul_right _ (by omega)
  refine ⟨⟨arcs_nodup h, ?_⟩, ?_⟩
  · rintro ⟨p, q⟩ hpq
    change p < side n m * side n m + 2 ∧ q < side n m * side n m + 2 ∧ p ≠ q
    rcases mem_arcs.mp hpq with ⟨x, hx, rfl, rfl⟩ | ⟨i, hi, c, hc, rfl, rfl⟩ |
      ⟨j, hj, c, hc, w, hw, hpq⟩ | ⟨r, hr, ⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩⟩
    · exact ⟨by omega, node_lt (by omega) (by omega), (node_ne _ _).1.symm⟩
    · exact ⟨node_lt (by omega) (by omega), node_lt (by omega) (by omega), by simp [node_inj]⟩
    · have := h j hj
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨node_lt (by omega) (by omega), node_lt (by omega) (by omega), by simp [node_inj]⟩
    · exact ⟨node_lt (by omega) (by omega), by omega, (node_ne _ _).2⟩
    · exact ⟨node_lt (by omega) (by omega), node_lt (by omega) (by omega), by simp [node_inj]⟩
  · change 0 < side n m * side n m + 2 ∧ 1 < side n m * side n m + 2 ∧ 0 ≠ 1 ∧ 0 < n + 3 * m ∧
      n + 3 * m ≤ side n m * side n m + 2 ∧ 0 < m + 4 ∧ m + 4 ≤ side n m * side n m + 2
    omega

/-! ### From paths to a coloring -/

private abbrev Chain (n m : ℕ) (a b : ℕ → ℕ) (p : List ℕ) : Prop :=
  p.IsChain fun u v => (u, v) ∈ arcs n m a b

private theorem source_out {q : ℕ} (h : (0, q) ∈ arcs n m a b) :
    ∃ x < n + 3 * m, q = node x 0 := by
  rcases mem_arcs.mp h with ⟨x, hx, -, h⟩ | ⟨_, -, _, -, h, -⟩ |
    ⟨_, -, _, -, _, -, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨_, -, ⟨h, -⟩ | ⟨_, -, h, -⟩⟩
  · exact ⟨x, hx, h⟩
  all_goals exact ((node_ne _ _).1 h.symm).elim

private theorem start_out {x q : ℕ} (h : (node x 0, q) ∈ arcs n m a b) :
    (x < n ∧ ∃ c < 3, q = node (3 * x + c) 1) ∨
      ∃ j c w, c < 3 ∧ (w = a j ∨ w = b j) ∧ x = n + 3 * j + c ∧
        q = node (3 * w + c) (j + 2) := by
  rcases mem_arcs.mp h with ⟨_, -, h, -⟩ | ⟨i, hi, c, hc, h, hq⟩ |
    ⟨j, -, c, hc, w, hw, ⟨h, hq⟩ | ⟨h, -⟩⟩ | ⟨_, -, ⟨h, -⟩ | ⟨_, -, h, -⟩⟩
  · exact ((node_ne _ _).1 h).elim
  · obtain rfl := (node_inj.mp h).1
    exact .inl ⟨hi, c, hc, hq⟩
  · exact .inr ⟨j, c, w, hc, hw, (node_inj.mp h).1, hq⟩
  all_goals have := (node_inj.mp h).2; omega

private theorem row_out {r k q : ℕ} (h : (node r (k + 1), q) ∈ arcs n m a b) :
    (q = 1 ∧ k = m) ∨ q = node r (k + 2) ∨ ∃ r', q = node r' 1 ∧ 0 < k := by
  rcases mem_arcs.mp h with ⟨_, -, h, -⟩ | ⟨_, -, _, -, h, -⟩ |
    ⟨j, -, _, -, _, -, ⟨h, -⟩ | ⟨h, hq⟩⟩ | ⟨_, -, ⟨h, hq⟩ | ⟨l, -, h, hq⟩⟩
  · exact ((node_ne _ _).1 h).elim
  · have := (node_inj.mp h).2; omega
  · have := (node_inj.mp h).2; omega
  · have := (node_inj.mp h).2; exact .inr (.inr ⟨_, hq, by omega⟩)
  · have := (node_inj.mp h).2; exact .inl ⟨hq, by omega⟩
  · obtain ⟨rfl, h⟩ := node_inj.mp h
    obtain rfl : k = l := by omega
    exact .inr (.inl hq)

-- A path from column `k + 1` of any row to `t` has at least `m + 1 - k` arcs.
private theorem le_length {p : List ℕ} {r k : ℕ} (hh : p.head? = some (node r (k + 1)))
    (hl : p.getLast? = some 1) (hc : Chain n m a b p) : m + 2 ≤ p.length + k := by
  induction p generalizing r k with
  | nil => simp at hh
  | cons u p ih =>
    obtain rfl : u = node r (k + 1) := by simpa using hh
    cases p with
    | nil => exact ((node_ne _ _).2 (by simpa using hl)).elim
    | cons v p =>
      obtain ⟨hv, hc⟩ := List.isChain_cons_cons.mp hc
      rw [List.getLast?_cons_cons] at hl
      rw [List.length_cons]
      rcases row_out hv with ⟨-, rfl⟩ | rfl | ⟨r', rfl, -⟩
      · rw [List.length_cons]; omega
      · have := ih (r := r) (k := k + 1) rfl hl hc; omega
      · have := ih (r := r') (k := 0) rfl hl hc; omega

-- If such a path is short enough, it stays in its row up to column `m + 1`.
private theorem mem_of_length_le {p : List ℕ} {r k : ℕ} (hh : p.head? = some (node r (k + 1)))
    (hl : p.getLast? = some 1) (hc : Chain n m a b p) (hs : p.length + k ≤ m + 3) {l : ℕ}
    (hk : k ≤ l) (hm : l ≤ m) : node r (l + 1) ∈ p := by
  induction p generalizing k with
  | nil => simp at hh
  | cons u p ih =>
    obtain rfl : u = node r (k + 1) := by simpa using hh
    obtain rfl | hk := hk.eq_or_lt
    · exact List.mem_cons_self
    cases p with
    | nil => exact ((node_ne _ _).2 (by simpa using hl)).elim
    | cons v p =>
      obtain ⟨hv, hc⟩ := List.isChain_cons_cons.mp hc
      rw [List.getLast?_cons_cons] at hl
      rw [List.length_cons] at hs
      rcases row_out hv with ⟨-, rfl⟩ | rfl | ⟨r', rfl, h⟩
      · omega
      · exact List.mem_cons_of_mem _ (ih (k := k + 1) rfl hl hc (by omega) hk)
      · have := le_length (k := 0) rfl hl hc; omega

private theorem coloring_of_feasible (hab : ∀ j < m, a j < n ∧ b j < n)
    (h : DirectedMaximumLengthBoundedDisjointPathsFeasible (inst n m a b)) :
    ∃ c : ℕ → Fin 3, ∀ j < m, c (a j) ≠ c (b j) := by
  obtain ⟨P, -, hP, hd⟩ := h
  have first (y : Fin (n + 3 * m)) : ∃ x : Fin (n + 3 * m), ∃ v p, P y = 0 :: node x 0 :: v :: p ∧
      (node x 0, v) ∈ arcs n m a b ∧ Chain n m a b (v :: p) ∧ (v :: p).getLast? = some 1 ∧
      (v :: p).length ≤ m + 3 := by
    obtain ⟨⟨hh, hl, -, hc⟩, hs⟩ := hP y
    change (P y).head? = some 0 at hh
    change (P y).getLast? = some 1 at hl
    change (P y).length ≤ m + 4 + 1 at hs
    generalize P y = p at *
    obtain _ | ⟨u, _ | ⟨v, p⟩⟩ := p
    · simp at hh
    · simp_all
    obtain rfl : u = 0 := by simpa using hh
    obtain ⟨hv, hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨x, hx, rfl⟩ := source_out hv
    obtain _ | ⟨v, p⟩ := p
    · exact ((node_ne _ _).2 (by simpa using hl)).elim
    obtain ⟨hv, hc⟩ := List.isChain_cons_cons.mp hc
    exact ⟨⟨x, hx⟩, v, p, rfl, hv, hc, by simpa using hl, by simpa using hs⟩
  choose g v p hy harc hc hl hs using first
  -- Different paths use different entries of column `0`, so every one of the `n + 3 * m` is used.
  have inj : Function.Injective g := by
    intro y y' h
    by_contra hne
    exact (hd y y' hne (node (g y) 0) (by simp [hy]) (by simp [hy, h])).elim
      (node_ne _ _).1 (node_ne _ _).2
  obtain ⟨y, hg⟩ := (Finite.injective_iff_surjective.mp inj).hasRightInverse
  have main (i : ℕ) (hi : i < n) : ∃ c : Fin 3, ∀ l ≤ m,
      node (3 * i + c) (l + 1) ∈ P (y ⟨i, by omega⟩) := by
    have h := harc (y ⟨i, by omega⟩)
    rw [hg] at h
    rcases start_out h with ⟨-, c, hc3, hv⟩ | ⟨j, c, w, -, -, hx, -⟩
    · refine ⟨⟨c, hc3⟩, fun l hm => ?_⟩
      rw [hy]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (mem_of_length_le (k := 0) (by rw [hv]; rfl) (hl _) (hc _) (hs _) (Nat.zero_le _) hm))
    · dsimp only at hx; omega
  choose! c mem using main
  refine ⟨c, fun j hj heq => ?_⟩
  let x : Fin (n + 3 * m) := ⟨n + 3 * j + c (a j), by omega⟩
  obtain ⟨w, hw, hv⟩ : ∃ w, (w = a j ∨ w = b j) ∧ v (y x) = node (3 * w + c (a j)) (j + 2) := by
    have h := harc (y x)
    rw [hg] at h
    rcases start_out h with ⟨hx, -⟩ | ⟨j', d, w, hd, hw, hx, hv⟩
    · dsimp only [x] at hx; omega
    · dsimp only [x] at hx
      obtain rfl : j = j' := by omega
      obtain rfl : c (a j) = d := by omega
      exact ⟨w, hw, hv⟩
  have hwn : w < n := by rcases hw with rfl | rfl; exacts [(hab j hj).1, (hab j hj).2]
  have hwc : c w = c (a j) := by rcases hw with rfl | rfl; exacts [rfl, heq.symm]
  have hne : y ⟨w, by omega⟩ ≠ y x := fun h => by
    have := congrArg Fin.val (hg.injective h)
    dsimp only [x] at this
    omega
  exact (hd _ _ hne _ (mem w hwn (j + 1) hj) (by simp [hy, hv, hwc])).elim
    (node_ne _ _).1 (node_ne _ _).2

/-! ### From a coloring to paths -/

private def line (m r : ℕ) : List ℕ :=
  (List.range (m + 1)).map (fun k => node r (k + 1)) ++ [1]

private theorem mem_line {r v : ℕ} : v ∈ line m r ↔ (∃ k ≤ m, v = node r (k + 1)) ∨ v = 1 := by
  simp [line, eq_comm]

private theorem line_chain {r : ℕ} (hr : r < 3 * (n + m)) : Chain n m a b (line m r) := by
  rw [line, Chain, List.isChain_append, List.isChain_map, List.isChain_range_succ]
  refine ⟨fun k hk => ?_, List.isChain_singleton _, ?_⟩
  · exact mem_arcs.mpr (.inr (.inr (.inr ⟨r, hr, .inr ⟨k, hk, rfl, rfl⟩⟩)))
  · simp only [List.getLast?_map, List.getLast?_range, List.head?_cons]
    simpa using mem_arcs.mpr (.inr (.inr (.inr ⟨r, hr, .inl ⟨rfl, rfl⟩⟩)))

private theorem line_nodup (r : ℕ) : (line m r).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range.map fun k k' h => ?_, List.nodup_singleton _, ?_⟩
  · exact Nat.succ_injective (node_inj.mp h).2
  · simp only [List.mem_map, List.mem_singleton]
    rintro _ ⟨k, -, rfl⟩ _ rfl
    exact (node_ne _ _).2

private theorem line_length (r : ℕ) : (line m r).length = m + 2 := by simp [line]

private theorem line_last (r : ℕ) : (line m r).getLast? = some 1 := by simp [line]

private theorem line_head (r : ℕ) : (line m r).head? = some (node r 1) := by
  simp [line, List.head?_append, List.head?_range]

-- The path of vertex `i` takes its row for the color `c i`. The path of edge `j` and color `d` goes
-- through the row for `d` of an end of the edge whose color is not `d`.
private def route (n m : ℕ) (a b : ℕ → ℕ) (c : ℕ → Fin 3) (x : ℕ) : List ℕ :=
  if x < n then 0 :: node x 0 :: line m (3 * x + c x)
  else
    let j := (x - n) / 3
    let d := (x - n) % 3
    0 :: node x 0 :: node (3 * (if c (a j) = d then b j else a j) + d) (j + 2) ::
      line m (3 * (n + j) + d)

-- `route n m a b c x` meets `node r k` only for `x = owner n c r k`.
private def owner (n : ℕ) (c : ℕ → Fin 3) (r k : ℕ) : ℕ :=
  if k = 0 then r
  else if r < 3 * n then
    if c (r / 3) = r % 3 then r / 3 else n + 3 * (k - 2) + r % 3
  else r - 2 * n

private theorem route_spec (hab : ∀ j < m, a j < n ∧ b j < n) {c : ℕ → Fin 3}
    (hc : ∀ j < m, c (a j) ≠ c (b j)) {x : ℕ} (hx : x < n + 3 * m) :
    (IsDirectedPath (arcs n m a b) 0 1 (route n m a b c x) ∧
      (route n m a b c x).length ≤ m + 4 + 1) ∧
    ∀ v ∈ route n m a b c x, v = 0 ∨ v = 1 ∨ ∃ r k, v = node r k ∧ owner n c r k = x := by
  have hs : (0, node x 0) ∈ arcs n m a b := mem_arcs.mpr (.inl ⟨x, hx, rfl, rfl⟩)
  have h0 : owner n c x 0 = x := rfl
  unfold route
  split
  · rename_i hxn
    refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, by simp [line_length]⟩, fun v hv => ?_⟩
    · change ([0, node x 0] ++ line m _).getLast? = _
      rw [List.getLast?_append, line_last]; rfl
    · simp [mem_line, line_nodup, node_inj, node_ne, (node_ne _ _).1.symm]
    · refine List.isChain_cons_cons.mpr ⟨hs, List.isChain_cons.mpr ⟨?_, line_chain (by omega)⟩⟩
      rw [line_head]
      rintro _ ⟨rfl⟩
      exact mem_arcs.mpr (.inr (.inl ⟨x, hxn, c x, (c x).isLt, rfl, rfl⟩))
    · simp only [List.mem_cons, mem_line] at hv
      rcases hv with rfl | rfl | ⟨k, -, rfl⟩ | rfl
      · exact .inl rfl
      · exact .inr (.inr ⟨_, _, rfl, h0⟩)
      · refine .inr (.inr ⟨_, _, rfl, ?_⟩)
        have h₁ : (3 * x + c x) / 3 = x := by omega
        have h₂ : (3 * x + c x) % 3 = c x := by omega
        simp [owner, h₁, h₂, show 3 * x + (c x : ℕ) < 3 * n by omega]
      · exact .inr (.inl rfl)
  · rename_i hxn
    obtain ⟨j, d, hj, hd, rfl⟩ : ∃ j d, j < m ∧ d < 3 ∧ x = n + 3 * j + d :=
      ⟨(x - n) / 3, (x - n) % 3, by omega, by omega, by omega⟩
    rw [show (n + 3 * j + d - n) / 3 = j by omega, show (n + 3 * j + d - n) % 3 = d by omega]
    obtain ⟨w, hw, hwn, hwd, he⟩ : ∃ w, (w = a j ∨ w = b j) ∧ w < n ∧ c w ≠ d ∧
        (if c (a j) = d then b j else a j) = w := by
      split
      · rename_i h
        exact ⟨_, .inr rfl, (hab j hj).2, fun h' => hc j hj (Fin.ext (h.trans h'.symm)), rfl⟩
      · rename_i h
        exact ⟨_, .inl rfl, (hab j hj).1, h, rfl⟩
    dsimp only
    rw [he]
    refine ⟨⟨⟨rfl, ?_, ?_, ?_⟩, by simp [line_length]⟩, fun v hv => ?_⟩
    · change ([0, node _ 0, node _ _] ++ line m _).getLast? = _
      rw [List.getLast?_append, line_last]; rfl
    · simp [mem_line, line_nodup, node_inj, node_ne, (node_ne _ _).1.symm]
      omega
    · refine List.isChain_cons_cons.mpr ⟨hs, List.isChain_cons_cons.mpr ⟨?_,
        List.isChain_cons.mpr ⟨?_, line_chain (by omega)⟩⟩⟩
      · exact mem_arcs.mpr (.inr (.inr (.inl ⟨j, hj, d, hd, w, hw, .inl ⟨rfl, rfl⟩⟩)))
      · rw [line_head]
        rintro _ ⟨rfl⟩
        exact mem_arcs.mpr (.inr (.inr (.inl ⟨j, hj, d, hd, w, hw, .inr ⟨rfl, rfl⟩⟩)))
    · simp only [List.mem_cons, mem_line] at hv
      rcases hv with rfl | rfl | rfl | ⟨k, -, rfl⟩ | rfl
      · exact .inl rfl
      · exact .inr (.inr ⟨_, _, rfl, h0⟩)
      · refine .inr (.inr ⟨_, _, rfl, ?_⟩)
        have h₁ : (3 * w + d) / 3 = w := by omega
        have h₂ : (3 * w + d) % 3 = d := by omega
        simp [owner, h₁, h₂, hwd, show 3 * w + d < 3 * n by omega]
      · refine .inr (.inr ⟨_, _, rfl, ?_⟩)
        simp [owner, show ¬ 3 * (n + j) + d < 3 * n by omega]
        omega
      · exact .inr (.inl rfl)

private theorem feasible_of_coloring (hab : ∀ j < m, a j < n ∧ b j < n) {c : ℕ → Fin 3}
    (hc : ∀ j < m, c (a j) ≠ c (b j)) :
    DirectedMaximumLengthBoundedDisjointPathsFeasible (inst n m a b) := by
  have spec (x : Fin (n + 3 * m)) := route_spec hab hc x.isLt
  have disj (x x' : Fin (n + 3 * m)) (hne : x ≠ x') (v : ℕ) (hv : v ∈ route n m a b c x)
      (hv' : v ∈ route n m a b c x') : v = 0 ∨ v = 1 := by
    rcases (spec x).2 v hv with h | h | ⟨r, k, rfl, h⟩
    · exact .inl h
    · exact .inr h
    rcases (spec x').2 _ hv' with h' | h' | ⟨r', k', he, h'⟩
    · exact .inl h'
    · exact .inr h'
    obtain ⟨rfl, rfl⟩ := node_inj.mp he
    exact (hne (Fin.ext (h.symm.trans h'))).elim
  refine ⟨fun x => route n m a b c x, fun x x' h => ?_, fun x => (spec x).1, disj⟩
  by_contra hne
  have hx : node x 0 ∈ route n m a b c x := by unfold route; split <;> simp
  exact (disj x x' hne _ hx (by dsimp only at h; rwa [← h])).elim (node_ne _ _).1 (node_ne _ _).2

private theorem inst_iff (hn : 0 < n) (h : ∀ j < m, a j < n ∧ b j < n ∧ a j ≠ b j) :
    directedMaximumLengthBoundedDisjointPathsDec (bitEncode (inst n m a b)) = true ↔
      ∃ c : ℕ → Fin 3, ∀ j < m, c (a j) ≠ c (b j) := by
  have hab : ∀ j < m, a j < n ∧ b j < n := fun j hj => ⟨(h j hj).1, (h j hj).2.1⟩
  simp only [directedMaximumLengthBoundedDisjointPathsDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (inst_wellFormed hn h)]
  exact ⟨coloring_of_feasible hab, fun ⟨_, hc⟩ => feasible_of_coloring hab hc⟩

/-! ### Writing the instance in polynomial time -/

private theorem polyNode {r k : List Bool → ℕ} (hr : PolyCount r) (hk : PolyCount k) :
    PolyCount fun x => node (r x) (k x) := by
  have h : PolyCount fun x => Nat.pair (r x) (k x) := by
    unfold PolyCount
    convert polyIte (hk.le hr) (((hr.mul hr).add hr).add hk) ((hk.mul hk).add hr) using 2 with x
    by_cases h : k x ≤ r x
    · simp [Nat.pair, h, h.not_gt]
    · simp [Nat.pair, h, not_le.mp h]
  exact h.add (.const 2)

-- The list of arcs `l x` can be written in polynomial time.
private def PolyArcs (l : List Bool → List (ℕ × ℕ)) : Prop := IsPolyTime fun x => bitEncode (l x)

private theorem PolyArcs.single {p q : List Bool → ℕ} (hp : PolyCount p) (hq : PolyCount q) :
    PolyArcs fun x => [(p x, q x)] := by
  change IsPolyTime fun x => delimit (delimit (bitEncode (p x)) ++ bitEncode (q x)) ++ []
  simpa only [List.append_nil, Function.comp_def] using
    (polyPack hp.binary hq.binary).comp polyDelimit

private theorem PolyArcs.append {l l' : List Bool → List (ℕ × ℕ)} (h : PolyArcs l)
    (h' : PolyArcs l') : PolyArcs fun x => l x ++ l' x := by
  unfold PolyArcs at *
  simp only [bitEncode_eq_flatMap, List.flatMap_append] at *
  exact polyAppend h h'

private theorem PolyArcs.loop {l : List Bool → ℕ} {f : List Bool → ℕ → List (ℕ × ℕ)}
    (hl : PolyCount l) (hf : PolyArcs fun s => f (afterFrame s) (firstFrame s).length) :
    PolyArcs fun x => (List.range (l x)).flatMap (f x) := by
  unfold PolyArcs at *
  simp only [bitEncode_eq_flatMap, List.flatMap_assoc] at *
  exact polyFlatMapRange hl hf

private theorem polyInst {n m : List Bool → ℕ} {a b : List Bool → ℕ → ℕ} (hn : PolyCount n)
    (hm : PolyCount m) (ha : PolyCount fun s => a (afterFrame s) (firstFrame s).length)
    (hb : PolyCount fun s => b (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => bitEncode (inst (n x) (m x) (a x) (b x)) := by
  -- In the body of a loop, `up` shifts to the variables outside it and `i` is the loop index.
  have up {f : List Bool → ℕ} (hf : PolyCount f) : PolyCount fun s => f (afterFrame s) :=
    polyAfterFrame.comp hf
  have i : PolyCount fun s => (firstFrame s).length := .length polyFirstFrame
  have three {f : List Bool → ℕ} (hf : PolyCount f) : PolyCount fun s => 3 * f s :=
    (PolyCount.const 3).mul hf
  have hJ := hn.add (three hm)
  have hR := three (hn.add hm)
  have hS := (hR.add hm).add (.const 2)
  have starts : PolyArcs fun x => (List.range (n x + 3 * m x)).flatMap fun y => [(0, node y 0)] :=
    .loop hJ (.single (.const 0) (polyNode i (.const 0)))
  have choices : PolyArcs fun x => (List.range (n x)).flatMap fun i =>
      (List.range 3).flatMap fun c => [(node i 0, node (3 * i + c) 1)] :=
    .loop hn (.loop (.const 3) (.single (polyNode (up i) (.const 0))
      (polyNode ((three (up i)).add i) (.const 1))))
  have tests : PolyArcs fun x => (List.range (m x)).flatMap fun j =>
      (List.range 3).flatMap fun c => [a x j, b x j].flatMap fun w =>
        [(node (n x + 3 * j + c) 0, node (3 * w + c) (j + 2)),
          (node (3 * w + c) (j + 2), node (3 * (n x + j) + c) 1)] := by
    have hs := polyNode (((up (up hn)).add (three (up i))).add i) (.const 0)
    have ht := polyNode ((three ((up (up hn)).add (up i))).add i) (.const 1)
    have hu := polyNode ((three (up ha)).add i) ((up i).add (.const 2))
    have hv := polyNode ((three (up hb)).add i) ((up i).add (.const 2))
    refine .loop hm (.loop (.const 3) ?_)
    simpa only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append] using
      ((PolyArcs.single hs hu).append (.single hu ht)).append
        ((PolyArcs.single hs hv).append (.single hv ht))
  have rows : PolyArcs fun x => (List.range (3 * (n x + m x))).flatMap fun r =>
      [(node r (m x + 1), 1)] ++ (List.range (m x)).flatMap fun k =>
        [(node r (k + 1), node r (k + 2))] :=
    .loop hR ((PolyArcs.single (polyNode i ((up hm).add (.const 1))) (.const 1)).append
      (.loop (up hm) (.single (polyNode (up i) (i.add (.const 1)))
        (polyNode (up i) (i.add (.const 2))))))
  exact polyPack ((hS.mul hS).add (.const 2)).binary
    (polyPack (((starts.append choices).append tests).append rows)
      (polyPack (PolyCount.const 0).binary (polyPack (PolyCount.const 1).binary
        (polyPack hJ.binary (hm.add (.const 4)).binary))))

/-! ### Reading a 3-COLOR instance -/

-- Write one frame for each edge. The state `none` skips the number of vertices; `some true` and
-- `some false` read the first and the second end of an edge.
private def edgeStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (if b then none else some true, [])
  | some true, b => if b then (some true, [true, true, true, true]) else (some false, [true, false])
  | some false, b => if b then (some false, [true, true]) else (some true, [false])

private def edgeFrames : List Bool → List Bool := scan edgeStep (fun _ => []) none

private theorem edgeFrames_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : edgeFrames (encodeE n es) =
    ((es.map fun e => delimit (List.replicate e.1 true) ++ List.replicate e.2 true).map
      delimit).flatten := by
  have second (v : ℕ) (x : List Bool) :
      scan edgeStep (fun _ => []) (some false) (List.replicate v true ++ false :: x) =
        delimit (List.replicate v true) ++ scan edgeStep (fun _ => []) (some true) x := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, edgeStep, delimit, ih]
  have first (u v : ℕ) (x : List Bool) : scan edgeStep (fun _ => []) (some true)
      (List.replicate u true ++ false :: (List.replicate v true ++ false :: x)) =
        delimit (delimit (List.replicate u true) ++ List.replicate v true) ++
          scan edgeStep (fun _ => []) (some true) x := by
    induction u with
    | zero => simp [scan, edgeStep, delimit, second]
    | succ u ih => simp [List.replicate_succ, scan, edgeStep, delimit, ih]
  rw [encodeE_eq]
  induction n with
  | succ n ih => simpa [List.replicate_succ, edgeFrames, scan, edgeStep] using ih
  | zero =>
    change scan edgeStep (fun _ => []) (some true) (edgeBits es) = _
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [show edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) by simp [edgeBits], first, ih]
      rfl

private def edgeCount (x : List Bool) : ℕ := (frameMarks (edgeFrames x)).length

private def fstEnd (x : List Bool) (j : ℕ) : ℕ :=
  (firstFrame (frameAt (bitEncode j) (edgeFrames x))).length

private def sndEnd (x : List Bool) (j : ℕ) : ℕ :=
  (afterFrame (frameAt (bitEncode j) (edgeFrames x))).length

private theorem edgeCount_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeCount (encodeE n es) = es.length := by
  rw [edgeCount, edgeFrames_encodeE, frameMarks_frames, List.length_replicate, List.length_map]

private theorem ends_encodeE (n : ℕ) {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    fstEnd (encodeE n es) j = es[j].1 ∧ sndEnd (encodeE n es) j = es[j].2 := by
  have h : frameAt (bitEncode j) (edgeFrames (encodeE n es)) =
      delimit (List.replicate es[j].1 true) ++ List.replicate es[j].2 true := by
    rw [frameAt, edgeFrames_encodeE, undelimitBlocks_flatten_delimit]
    simp [hj]
  rw [fstEnd, sndEnd, h, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    List.length_replicate]
  exact ⟨rfl, rfl⟩

-- The number of vertices is replaced by the length of the input, which adds isolated vertices.
private def reduce (x : List Bool) : List Bool :=
  bitEncode (inst x.length (edgeCount x) (fstEnd x) (sndEnd x))

private theorem polyReduce : IsPolyTime reduce := by
  have he : IsPolyTime edgeFrames := polyScan _ _ _
  have hat : IsPolyTime fun s => frameAt (bitEncode (firstFrame s).length)
      (edgeFrames (afterFrame s)) :=
    polyFrameAt (PolyCount.length polyFirstFrame).binary (polyAfterFrame.comp he)
  exact polyInst (.length (polyDecode polyEncode)) (.length (he.comp (polyScan _ _ _)))
    (.length (hat.comp polyFirstFrame)) (.length (hat.comp polyAfterFrame))

private theorem reduce_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    directedMaximumLengthBoundedDisjointPathsDec (reduce (encodeE n es)) = true ↔
      ∃ c, ColProper c es := by
  have hn : n < (encodeE n es).length := by simp [encodeE]
  rw [reduce, edgeCount_encodeE, inst_iff (by omega) fun j hj => ?_]
  · refine exists_congr fun c => ⟨fun h e he => ?_, fun h j hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      have := h j hj
      rwa [(ends_encodeE n hj).1, (ends_encodeE n hj).2] at this
    · rw [(ends_encodeE n hj).1, (ends_encodeE n hj).2]
      exact h _ (List.getElem_mem hj)
  · have := hb _ (List.getElem_mem hj)
    rw [(ends_encodeE n hj).1, (ends_encodeE n hj).2]
    omega

/-- **SAT reduces to DIRECTED MAXIMUM LENGTH-BOUNDED DISJOINT PATHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND41], comment; Itai, Perl, and
Shiloach (1982). -/
public theorem satDec_polyManyOneRed_directedMaximumLengthBoundedDisjointPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec directedMaximumLengthBoundedDisjointPathsDec := by
  refine ⟨reduce ∘ reduceCol, isPolyTime_reduceCol.comp polyReduce, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩,
    colorable_iff_exists_colProper hb, reduce_iff hb]

end MetaMathlibExt.Complexity.NPComplete.DirectedMaximumLengthBoundedDisjointPaths
