/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Parity

/-!
# Removing two squares from a chessboard: when dominoes can tile the rest

A domino covers two squares that share a side. When can the squares of a board with two squares
removed be covered by dominoes, each square exactly once? Color the squares like a chessboard; a
domino covers one square of each color. On every board, removing two distinct squares of the same
color leaves no tiling: the board has as many squares of each color, or one more of one color, and
the removal breaks this balance by two. On the board with $8$ rows and $8$ columns, for every two
squares of opposite colors, dominoes tile the rest: a closed tour of the board through adjacent
squares alternates colors, so the two removed squares cut it into two paths with an even number of
squares each, and consecutive squares of each path form the dominoes.

**Setting.** The board with $m$ rows and $n$ columns is Mathlib's box product of two path graphs,
whose vertices are the squares $(r, c)$ with $r < m$ and $c < n$, two squares being adjacent when
they share a side. A domino tiling of a region is a matching in the sense of
`SimpleGraph.Subgraph.IsMatching` whose set of vertices is the region. The color of $(r, c)$ is the
parity of $r + c$.

* `not_tiling_of_same_color`: on every board, removing two distinct squares of the same color
  leaves a region without a domino tiling.
* `exists_tiling_eight`: for every two squares of opposite colors of the $8 \times 8$ board,
  dominoes tile the rest.

## References

* J. McCarthy, *A tough nut for proof procedures*, Stanford Artificial Intelligence Project Memo 16
  (1964).
* R. Honsberger, *Mathematical Gems*, Mathematical Association of America (1973), which reports
  the argument of R. E. Gomory.
-/

@[expose] public section

namespace MetaMathlibExt.MutilatedBoard

open Finset SimpleGraph

-- Adjacency on the board: the squares differ by one in exactly one coordinate.
private theorem adj_iff {m n : ℕ} {p q : Fin m × Fin n} :
    (pathGraph m □ pathGraph n).Adj p q ↔
      ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
        ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1 = q.1) := by
  simp [boxProd_adj, pathGraph_adj]

-- The sign of a square: `1` on one color and `-1` on the other.
private def sgn {m n : ℕ} (p : Fin m × Fin n) : ℤ := (-1) ^ (p.1.val + p.2.val)

-- Adjacent squares have opposite signs.
private theorem sgn_add_sgn {m n : ℕ} {p q : Fin m × Fin n}
    (h : (pathGraph m □ pathGraph n).Adj p q) : sgn p + sgn q = 0 := by
  rw [adj_iff] at h
  simp only [Fin.ext_iff] at h
  unfold sgn
  rcases (show q.1.val + q.2.val = p.1.val + p.2.val + 1 ∨
      p.1.val + p.2.val = q.1.val + q.2.val + 1 by omega) with h' | h'
  · rw [h', pow_succ]
    ring
  · rw [h', pow_succ]
    ring

open scoped Classical in
-- The squares covered by a matching carry signs of sum `0`.
private theorem sum_sgn_verts {m n : ℕ} {M : (pathGraph m □ pathGraph n).Subgraph}
    (hM : M.IsMatching) : ∑ p ∈ univ.filter (· ∈ M.verts), sgn p = 0 := by
  classical
  refine sum_involution (fun p hp => (hM (mem_filter.1 hp).2).choose) (fun p hp => ?_)
    (fun p hp _ => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · exact sgn_add_sgn (hM (mem_filter.1 hp).2).choose_spec.1.adj_sub
  · exact (M.adj_sub (hM (mem_filter.1 hp).2).choose_spec.1).ne.symm
  · exact mem_filter.2 ⟨mem_univ _, (hM (mem_filter.1 hp).2).choose_spec.1.snd_mem⟩
  · have h1 := (hM (mem_filter.1 hp).2).choose_spec.1
    exact ((hM h1.snd_mem).choose_spec.2 p h1.symm).symm

-- An alternating sum `1 - 1 + 1 - ⋯` of `m` terms is `0` for even `m` and `1` for odd `m`.
private theorem alternating_sum (m : ℕ) :
    ∑ r : Fin m, ((-1 : ℤ) ^ r.val) = if Even m then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun r => (-1 : ℤ) ^ r)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases hm : Even m
    · simp [hm, hm.neg_one_pow, Nat.even_add_one]
    · have ho : Odd m := Nat.not_even_iff_odd.1 hm
      simp [hm, ho.neg_one_pow, Nat.even_add_one]

-- The signs of all the squares of a board add up to `0` or `1`.
private theorem sum_sgn_univ (m n : ℕ) :
    ∑ p : Fin m × Fin n, sgn p = 0 ∨ ∑ p : Fin m × Fin n, sgn p = 1 := by
  have h : ∑ p : Fin m × Fin n, sgn p =
      (∑ r : Fin m, ((-1 : ℤ) ^ r.val)) * ∑ c : Fin n, ((-1 : ℤ) ^ c.val) := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
    simp only [sgn, pow_add]
  rw [h, alternating_sum, alternating_sum]
  split_ifs <;> simp

-- The sign of a square is `1` or `-1`, and it depends only on the color.
private theorem sgn_eq {m n : ℕ} {p q : Fin m × Fin n}
    (h : (p.1.val + p.2.val) % 2 = (q.1.val + q.2.val) % 2) : sgn p = sgn q := by
  unfold sgn
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- **For every board with $m$ rows and $n$ columns, removing two distinct squares of the same color
leaves a region without a domino tiling.** For two distinct squares $p$ and $q$ whose sums of
coordinates have the same parity, no matching of the board graph has the squares other than $p$ and
$q$ as its set of vertices.

Source: in substance, J. McCarthy, *A tough nut for proof procedures*, Stanford Artificial
Intelligence Project Memo 16 (1964). Derived here: this statement. -/
theorem not_tiling_of_same_color {m n : ℕ} {p q : Fin m × Fin n} (hpq : p ≠ q)
    (hcol : (p.1.val + p.2.val) % 2 = (q.1.val + q.2.val) % 2) :
    ¬ ∃ M : (pathGraph m □ pathGraph n).Subgraph, M.IsMatching ∧ M.verts = {p, q}ᶜ := by
  classical
  rintro ⟨M, hM, hverts⟩
  have h0 := sum_sgn_verts hM
  have hsplit := sum_filter_add_sum_filter_not univ (· ∈ M.verts) (sgn (m := m) (n := n))
  have hnot : (univ.filter fun p => p ∉ M.verts) = {p, q} := by
    ext x
    simp only [hverts, mem_filter, mem_univ, true_and, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_not, mem_insert, mem_singleton]
  rw [hnot, sum_pair hpq, h0, zero_add, sgn_eq hcol] at hsplit
  have hq : sgn q = 1 ∨ sgn q = -1 := neg_one_pow_eq_or ℤ _
  rcases sum_sgn_univ m n with h | h <;> rcases hq with h' | h' <;> omega

-- The starting positions of the pairs of consecutive vertices of the tiling of a path.
private def Starts (N j t : ℕ) : Prop := t + 1 < N ∧ ((t % 2 = 1 ∧ t < j) ∨ (t % 2 = 0 ∧ j < t))

-- Removing the first vertex and a vertex at an odd position of a path with an even number of
-- vertices leaves a region tiled by pairs of consecutive vertices.
private theorem exists_matching_path {V : Type*} {G : SimpleGraph V} {N : ℕ} (hN : N % 2 = 0)
    (g : Fin N → V) (hg : Function.Injective g)
    (hadj : ∀ t (h : t + 1 < N), G.Adj (g ⟨t, Nat.lt_of_succ_lt h⟩) (g ⟨t + 1, h⟩))
    (j : Fin N) (hj : j.val % 2 = 1) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      M.verts = {v | ∃ s : Fin N, v = g s ∧ s.val ≠ 0 ∧ s.val ≠ j.val} := by
  have hgi : ∀ {a b : ℕ} {ha : a < N} {hb : b < N}, g ⟨a, ha⟩ = g ⟨b, hb⟩ → a = b :=
    fun h => Fin.mk.inj (hg h)
  refine ⟨{
    verts := {v | ∃ s : Fin N, v = g s ∧ s.val ≠ 0 ∧ s.val ≠ j.val}
    Adj := fun u v => ∃ t, ∃ h : Starts N j t,
      (u = g ⟨t, Nat.lt_of_succ_lt h.1⟩ ∧ v = g ⟨t + 1, h.1⟩) ∨
        (v = g ⟨t, Nat.lt_of_succ_lt h.1⟩ ∧ u = g ⟨t + 1, h.1⟩)
    adj_sub := ?_
    edge_vert := ?_
    symm := ?_ }, ?_, rfl⟩
  · rintro u v ⟨t, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hadj t h.1
    · exact (hadj t h.1).symm
  · rintro u v ⟨t, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨_, rfl, ?_, ?_⟩ <;> (simp only; unfold Starts at h; omega)
    · refine ⟨_, rfl, ?_, ?_⟩ <;> (simp only; unfold Starts at h; omega)
  · exact ⟨fun u v ⟨t, h, h'⟩ => ⟨t, h, h'.symm⟩⟩
  · rintro v ⟨⟨s, hs⟩, rfl, hs0, hsj⟩
    simp only at hs0 hsj
    have hjN := j.isLt
    by_cases hT : Starts N j s
    · refine ⟨g ⟨s + 1, hT.1⟩, ⟨s, hT, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨t, ht, ⟨h1, rfl⟩ | ⟨rfl, h1⟩⟩
      · obtain rfl := hgi h1
        rfl
      · obtain rfl := hgi h1
        unfold Starts at hT ht
        omega
    · have hT' : Starts N j (s - 1) := by
        unfold Starts at hT ⊢
        omega
      have hs1 : s - 1 + 1 = s := by omega
      refine ⟨g ⟨s - 1, by omega⟩, ⟨s - 1, hT', Or.inr ⟨rfl, by simp only [hs1]⟩⟩, ?_⟩
      rintro w ⟨t, ht, ⟨h1, rfl⟩ | ⟨rfl, h1⟩⟩
      · obtain rfl := hgi h1
        exact absurd ht hT
      · have := hgi h1
        congr 1
        exact Fin.ext (by simp only; omega)

-- A closed tour of the 8 × 8 board through adjacent squares: down the first column, then row by
-- row back up through the other columns.
private def tour (t : Fin 64) : Fin 8 × Fin 8 :=
  if h : t.val < 8 then (⟨t.val, h⟩, 0)
  else
    (⟨7 - (t.val - 8) / 7, by omega⟩,
      ⟨if ((t.val - 8) / 7) % 2 = 0 then 1 + (t.val - 8) % 7 else 7 - (t.val - 8) % 7,
        by split <;> omega⟩)

-- The position of a square in the tour.
private def tourIndex (p : Fin 8 × Fin 8) : Fin 64 :=
  if h : p.2.val = 0 then ⟨p.1.val, by omega⟩
  else
    ⟨8 + 7 * (7 - p.1.val) + (if (7 - p.1.val) % 2 = 0 then p.2.val - 1 else 7 - p.2.val),
      by split <;> omega⟩

-- The tour visits every square once.
private theorem tourIndex_tour : ∀ t, tourIndex (tour t) = t := by decide

-- The tour visits every square.
private theorem tour_tourIndex : ∀ p, tour (tourIndex p) = p := by decide

-- Consecutive squares of the tour, the last and the first included, are adjacent.
private theorem tour_adj (t : Fin 64) :
    (pathGraph 8 □ pathGraph 8).Adj (tour t) (tour (t + 1)) := by
  rw [adj_iff]
  revert t
  decide

-- The color of the square at position `t` of the tour is the parity of `t`.
private theorem tour_color : ∀ t, ((tour t).1.val + (tour t).2.val) % 2 = t.val % 2 := by decide

/-- **For every two squares of opposite colors of the $8 \times 8$ board, dominoes tile the rest.**
For two squares $p$ and $q$ of the board with $8$ rows and $8$ columns whose sums of coordinates
have different parities, some matching of the board graph has the squares other than $p$ and $q$ as
its set of vertices.

Source: in substance, the argument of R. E. Gomory as reported by R. Honsberger, *Mathematical
Gems*, Mathematical Association of America (1973). Derived here: this statement. -/
theorem exists_tiling_eight {p q : Fin 8 × Fin 8}
    (hcol : (p.1.val + p.2.val) % 2 ≠ (q.1.val + q.2.val) % 2) :
    ∃ M : (pathGraph 8 □ pathGraph 8).Subgraph, M.IsMatching ∧ M.verts = {p, q}ᶜ := by
  set ip := tourIndex p
  set j := tourIndex q
  have hp : tour ip = p := tour_tourIndex p
  have hq : tour j = q := tour_tourIndex q
  have hinj : Function.Injective tour :=
    Function.LeftInverse.injective tourIndex_tour
  have hij : ip.val % 2 ≠ j.val % 2 := by
    rw [← tour_color, ← tour_color, hp, hq]
    exact hcol
  have hstep : ∀ t (h : t + 1 < 64), ip + ⟨t + 1, h⟩ = (ip + ⟨t, Nat.lt_of_succ_lt h⟩) + 1 := by
    intro t h
    ext
    simp only [Fin.val_add, Fin.val_one]
    omega
  obtain ⟨M, hM, hverts⟩ := exists_matching_path (G := pathGraph 8 □ pathGraph 8) (N := 64)
    (by decide) (fun t => tour (ip + t)) (fun a b h => add_left_cancel (hinj h))
    (fun t h => by simp only [hstep t h]; exact tour_adj _) (j - ip) (by
      rw [Fin.val_sub]
      omega)
  refine ⟨M, hM, ?_⟩
  rw [hverts]
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or]
  constructor
  · rintro ⟨s, rfl, hs0, hsj⟩
    refine ⟨fun h => hs0 ?_, fun h => hsj ?_⟩
    · rw [← hp] at h
      have := add_eq_left.1 (hinj h)
      rw [this]
      rfl
    · rw [← hq] at h
      rw [← hinj h, add_sub_cancel_left]
  · rintro ⟨hvp, hvq⟩
    refine ⟨tourIndex v - ip, by rw [add_sub_cancel, tour_tourIndex], fun h => hvp ?_,
      fun h => hvq ?_⟩
    · have : tourIndex v - ip = 0 := Fin.ext h
      rw [← tour_tourIndex v, sub_eq_zero.1 this, hp]
    · have : tourIndex v - ip = j - ip := Fin.ext h
      rw [← tour_tourIndex v, sub_left_inj.1 this, hq]

end MetaMathlibExt.MutilatedBoard
