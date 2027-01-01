/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SnortKnightGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The 4 × n chessboard has no closed knight's tour

Can a knight visit every square of a chessboard once and come back to the square it started from?
On a board with $4$ rows and $n$ columns it cannot, for every $n$; for $n = 0$ the board has no
square. A tour that does not come back can exist: the board with $4$ rows and $3$ columns has one.

**Setting.** The squares are the pairs $(r, c)$ with $r < 4$ and $c < n$, the row first; two squares
are adjacent when their difference is a knight's move $(\pm 1, \pm 2)$ or $(\pm 2, \pm 1)$, in the
knight's graph `MetaMathlibExt.knightGraph`. A closed tour is a Hamiltonian cycle of this graph in
the sense of Mathlib's `SimpleGraph.Walk.IsHamiltonianCycle`: a closed walk that visits every square
exactly once before it comes back.

* `not_isHamiltonianCycle`: for every $n$, the knight's graph of the $4 \times n$ board has no
  Hamiltonian cycle.

## References

* A. J. Schwenk, *Which rectangular chessboards have a knight's tour?*, Mathematics Magazine 64
  (1991), where the argument is credited to L. Pósa.
-/

@[expose] public section

namespace Cslib.Planning.ClosedKnightTour

open Finset SimpleGraph MetaMathlibExt

-- A knight's move changes the row by one and the column by two, or the row by two and the column
-- by one.
private theorem moves_of_adj {m n : ℕ} {p q : Fin m × Fin n} (h : (knightGraph m n).Adj p q) :
    ((q.1 : ℤ) - p.1 = 1 ∨ (q.1 : ℤ) - p.1 = -1) ∧
        ((q.2 : ℤ) - p.2 = 2 ∨ (q.2 : ℤ) - p.2 = -2) ∨
      ((q.1 : ℤ) - p.1 = 2 ∨ (q.1 : ℤ) - p.1 = -2) ∧
        ((q.2 : ℤ) - p.2 = 1 ∨ (q.2 : ℤ) - p.2 = -1) := by
  rw [knightGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h⟩ := h
  simp only [abs_eq (show (0 : ℤ) ≤ 1 by decide), abs_eq (show (0 : ℤ) ≤ 2 by decide)] at h
  omega

-- A square of the outer rows, `0` and `3`.
private def Outer {n : ℕ} (p : Fin 4 × Fin n) : Prop := p.1.val = 0 ∨ p.1.val = 3

-- A knight move from an outer row lands in an inner row.
private theorem not_outer_of_adj {n : ℕ} {p q : Fin 4 × Fin n} (h : (knightGraph 4 n).Adj p q)
    (hp : Outer p) : ¬ Outer q := by
  have h := moves_of_adj h
  have := p.1.isLt
  have := q.1.isLt
  unfold Outer at *
  omega

-- A knight move changes the color of the square.
private theorem color_adj {n : ℕ} {p q : Fin 4 × Fin n} (h : (knightGraph 4 n).Adj p q) :
    (q.1.val + q.2.val) % 2 = (p.1.val + p.2.val + 1) % 2 := by
  have h := moves_of_adj h
  omega

-- A sum over `2m` positions as a sum over `m` pairs of positions.
private theorem sum_range_two_mul (t : ℕ → ℕ) (m : ℕ) :
    ∑ x ∈ range (2 * m), t x = ∑ j ∈ range m, (t (2 * j) + t (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

-- On a cycle of `4m` positions, `2m` marked positions with no two cyclically consecutive are
-- all even or all odd.
private theorem parity_of_marks {m : ℕ} (O : ℕ → Prop) [DecidablePred O]
    (hno : ∀ x, x + 1 < 4 * m → ¬ (O x ∧ O (x + 1))) (hwrap : ¬ (O (4 * m - 1) ∧ O 0))
    (hcount : #((range (4 * m)).filter O) = 2 * m) :
    ∃ r, ∀ x < 4 * m, O x → x % 2 = r := by
  classical
  set t : ℕ → ℕ := fun x => if O x then 1 else 0 with ht
  have hsum : ∑ j ∈ range (2 * m), (t (2 * j) + t (2 * j + 1)) = ∑ j ∈ range (2 * m), 1 := by
    rw [← sum_range_two_mul, show 2 * (2 * m) = 4 * m by omega, sum_const, card_range,
      smul_eq_mul, mul_one, ← hcount, card_filter]
  have hle : ∀ j ∈ range (2 * m), t (2 * j) + t (2 * j + 1) ≤ 1 := by
    intro j hj
    rw [mem_range] at hj
    have := hno (2 * j) (by omega)
    simp only [ht]
    split_ifs <;> simp_all
  have hpair := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  -- exactly one of the two positions of each pair is marked
  have hone : ∀ j < 2 * m, (O (2 * j) ↔ ¬ O (2 * j + 1)) := by
    intro j hj
    have := hpair j (mem_range.2 hj)
    simp only [ht] at this
    split_ifs at this <;> simp_all
  -- a mark at an odd position passes to the next pair
  have hstep : ∀ j, j + 1 < 2 * m → O (2 * j + 1) → O (2 * (j + 1) + 1) := by
    intro j hj h
    have h1 : ¬ O (2 * j + 2) := fun h' => hno (2 * j + 1) (by omega) ⟨h, h'⟩
    have h2 := hone (j + 1) hj
    rw [show 2 * (j + 1) = 2 * j + 2 by omega] at h2 ⊢
    tauto
  have hfwd : ∀ k j, j + k < 2 * m → O (2 * j + 1) → O (2 * (j + k) + 1) := by
    intro k
    induction k with
    | zero => intro j _ h; simpa using h
    | succ k ih =>
      intro j hjk h
      rw [show j + (k + 1) = (j + k) + 1 by omega]
      exact hstep _ hjk (ih j (by omega) h)
  by_cases hodd : ∃ j < 2 * m, O (2 * j + 1)
  · obtain ⟨j, hj, hjo⟩ := hodd
    have hlast : O (2 * (2 * m - 1) + 1) := by
      have := hfwd (2 * m - 1 - j) j (by omega) hjo
      rwa [show j + (2 * m - 1 - j) = 2 * m - 1 by omega] at this
    have h0 : O 1 := by
      have hn0 : ¬ O 0 := fun h' =>
        hwrap ⟨by rwa [show 4 * m - 1 = 2 * (2 * m - 1) + 1 by omega], h'⟩
      have := hone 0 (by omega)
      simp only [mul_zero, zero_add] at this
      tauto
    refine ⟨1, fun x hi hO => ?_⟩
    by_contra hpar
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
    have hk := hfwd k 0 (by omega) (by simpa using h0)
    rw [zero_add] at hk
    exact (hone k (by omega)).1 hO hk
  · simp only [not_exists, not_and] at hodd
    refine ⟨0, fun x hi hO => ?_⟩
    by_contra hpar
    obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    exact hodd k (by omega) hO

/-- **For every $n$, the knight's graph of the board with $4$ rows and $n$ columns has no
Hamiltonian cycle: no closed knight's tour exists on such a board.** For every natural number $n$
and every square $u$ of the board with $4$ rows and $n$ columns, no closed walk from $u$ along
knight's moves visits every square exactly once before it comes back to $u$; for $n = 0$ the board
has no square.

Source: in substance, A. J. Schwenk, *Which rectangular chessboards have a knight's tour?*,
Mathematics Magazine 64 (1991), where the argument is credited to L. Pósa. Derived here: this
statement. -/
theorem not_isHamiltonianCycle {n : ℕ} {u : Fin 4 × Fin n} (p : (knightGraph 4 n).Walk u u) :
    ¬ p.IsHamiltonianCycle := by
  intro hp
  classical
  have hn : 0 < n := u.2.pos
  have hL : p.length = 4 * n := by
    rw [hp.length_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  -- the squares of the cycle after its start, in order
  set g : ℕ → Fin 4 × Fin n := fun x => p.getVert (x + 1) with hg
  have ht : p.tail.support.length = 4 * n := by
    rw [Walk.length_support, Walk.length_tail_add_one hp.not_nil, hL]
  set e := hp.isHamiltonian_tail.getVertEquiv with he_def
  have he : ∀ x : Fin p.tail.support.length, e x = g x := fun x => by
    simp [e, g, Walk.getVert_tail]
  have hsurj : ∀ v, ∃ x < 4 * n, g x = v := fun v =>
    ⟨e.symm v, by have := (e.symm v).2; omega, by rw [← he, e.apply_symm_apply]⟩
  have hinj : ∀ x j, x < 4 * n → j < 4 * n → g x = g j → x = j := by
    intro x j hi hj hij
    have := e.injective (a₁ := ⟨x, by omega⟩) (a₂ := ⟨j, by omega⟩) (by rw [he, he]; exact hij)
    simpa using this
  have hadj : ∀ x, x + 1 < 4 * n → (knightGraph 4 n).Adj (g x) (g (x + 1)) := fun x hi =>
    p.adj_getVert_succ (by omega)
  have hwrap : (knightGraph 4 n).Adj (g (4 * n - 1)) (g 0) := by
    have h1 : g (4 * n - 1) = u := by
      simp only [g]
      rw [show 4 * n - 1 + 1 = p.length by omega, Walk.getVert_length]
    have h2 := p.adj_getVert_succ (i := 0) (by omega)
    rw [Walk.getVert_zero] at h2
    rw [h1]
    exact h2
  -- the outer squares fill half of the positions
  have hcount : #((range (4 * n)).filter fun x => Outer (g x)) = 2 * n := by
    have h1 : ((range (4 * n)).filter fun x => Outer (g x)).image g = univ.filter Outer := by
      ext v
      simp only [mem_image, mem_filter, mem_range, mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨-, hi⟩, rfl⟩
        exact hi
      · intro hv
        obtain ⟨x, hi, rfl⟩ := hsurj v
        exact ⟨x, ⟨hi, hv⟩, rfl⟩
    have h2 : #(univ.filter (Outer (n := n))) = 2 * n := by
      rw [show univ.filter (Outer (n := n)) =
          (univ.filter fun a : Fin 4 => a.val = 0 ∨ a.val = 3) ×ˢ (univ : Finset (Fin n)) by
        ext ⟨a, b⟩
        simp [Outer]]
      rw [card_product, card_univ, Fintype.card_fin]
      rfl
    rw [← h2, ← h1, card_image_of_injOn]
    intro x hi j hj hij
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
    exact hinj x j hi.1 hj.1 hij
  obtain ⟨r, hr⟩ := parity_of_marks (fun x => Outer (g x))
    (fun x hi h => not_outer_of_adj (hadj x hi) h.1 h.2)
    (fun h => not_outer_of_adj hwrap h.1 h.2) hcount
  -- the color along the cycle alternates
  have hcol : ∀ x < 4 * n,
      ((g x).1.val + (g x).2.val) % 2 = ((g 0).1.val + (g 0).2.val + x) % 2 := by
    intro x hi
    induction x with
    | zero => simp
    | succ x ih =>
      have h1 := color_adj (hadj x hi)
      have h2 := ih (by omega)
      omega
  obtain ⟨i0, hi0, h0⟩ := hsurj (⟨0, by omega⟩, ⟨0, hn⟩)
  obtain ⟨i1, hi1, h1⟩ := hsurj (⟨3, by omega⟩, ⟨0, hn⟩)
  have e0 := hr i0 hi0 (by simp [h0, Outer])
  have e1 := hr i1 hi1 (by simp [h1, Outer])
  have c0 := hcol i0 hi0
  have c1 := hcol i1 hi1
  rw [h0] at c0
  rw [h1] at c1
  simp only at c0 c1
  omega

end Cslib.Planning.ClosedKnightTour
