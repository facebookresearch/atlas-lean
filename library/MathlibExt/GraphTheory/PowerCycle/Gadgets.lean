/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PowerCycle.Links
import Mathlib.Tactic.Linarith

/-!
# Closing a chain at a power of two

Record all the lengths simultaneously. After visiting `j` switches the open chain
realizes each of `l, l+2, …, l+2j` inside the same reservation. Stop shortly before
the target and connect back to the protected first arm. The resulting lengths are
even, and enough switches have been visited to fill the remaining gap exactly.
-/

@[expose] public section

-- Both arm sizes are powers with exponent at most 1000.
set_option exponentiation.threshold 1000

open Finset SimpleGraph

namespace MathlibExt.GraphTheory.PowerCycle

universe u
variable {V : Type u} {G : SimpleGraph V} {X F C L : Finset V} {x z a b : V}
  {y l j k i N D : ℕ} {e : ℝ}

private structure Track (G : SimpleGraph V) (F : Finset V) (x z : V) (l j : ℕ) : Prop where
  start : x ∈ F
  stop : z ∈ F
  ne : x ≠ z
  paths : ∀ t ≤ j, ∃ I ⊆ F, x ∉ I ∧ z ∉ I ∧ Piece G I x z (l + 2 * t)

private theorem track (s : Switch G C a b k) : Track G C a b k 1 := by
  refine ⟨s.left, s.right, s.ne, ?_⟩
  intro t ht
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · simpa using s.short
  · simpa using s.long

variable [DecidableEq V]

private theorem Track.extend (p : Track G F x z l j) (q : Piece G L z a i)
    (s : Switch G C a b k) (d : Disjoint F L) (dc : Disjoint (F ∪ L) C) :
    Track G (F ∪ L ∪ C) x b (l + (i + k)) (j + 1) := by
  have xe : x ∈ F ∪ L := mem_union_left _ p.start
  have ze : z ∈ F ∪ L := mem_union_left _ p.stop
  have out := Finset.disjoint_left.mp dc xe
  have ne : x ≠ b := fun eq => out (eq.symm ▸ s.right)
  refine ⟨mem_union_left _ xe, mem_union_right _ s.right, ne, ?_⟩
  intro t ht
  obtain ⟨I, hi, hix, hiz, r⟩ := p.paths (min t j) (min_le_right _ _)
  obtain ⟨J, hj, hja, hjb, u⟩ := (track s).paths (t - min t j) (by omega)
  let K := insert z (I ∪ L)
  have sub : K ⊆ F ∪ L := insert_subset ze (union_subset_union hi Subset.rfl)
  have rs : Piece G K x a (l + 2 * min t j + i) := r.join q (d.mono_left hi) hiz
    (Finset.disjoint_left.mp d p.stop) (subset_union_left.trans (subset_insert _ _))
    (subset_union_right.trans (subset_insert _ _)) (mem_insert_self _ _)
  let M := insert a (K ∪ J)
  have hM : M ⊆ F ∪ L ∪ C := insert_subset (mem_union_right _ s.left) (union_subset_union sub hj)
  have hxb : x ∉ K := by simp [K, p.ne, hix, Finset.disjoint_left.mp d p.start]
  have hbK : b ∉ K := Finset.disjoint_right.mp (dc.mono_left sub) s.right
  have hxa : x ≠ a := fun eq => out (eq.symm ▸ s.left)
  refine ⟨M, hM, by simp [M, hxa, hxb, show x ∉ J from fun g => out (hj g)],
    by simp [M, s.ne.symm, hbK, hjb], ?_⟩
  rw [show l + (i + k) + 2 * t = l + 2 * min t j + i + (k + 2 * (t - min t j)) by omega]
  exact rs.join u (dc.mono sub hj) (Finset.disjoint_right.mp (dc.mono_left sub) s.left) hja
    (subset_union_left.trans (subset_insert _ _)) (subset_union_right.trans (subset_insert _ _))
    (mem_insert_self _ _)

omit [DecidableEq V] in
private theorem Track.close (p : Track G F x z l j) (q : Piece G L z x i)
    (d : Disjoint F L) (t : ℕ) (ht : t ≤ j) : Circuit G (l + i + 2 * t) := by
  classical
  obtain ⟨I, hi, hix, hiz, r⟩ := p.paths _ ht
  rw [show l + i + 2 * t = l + 2 * t + i by omega]
  have h : Piece G (insert z (I ∪ L)) x x (l + 2 * t + i) := r.join q (d.mono_left hi) hiz
    (Finset.disjoint_left.mp d p.stop) (subset_union_left.trans (subset_insert _ _))
    (subset_union_right.trans (subset_insert _ _)) (mem_insert_self _ _)
  exact h.close (by simp [p.ne, hix, Finset.disjoint_left.mp d p.start])

private def OpenChain (G : SimpleGraph V) (X : Finset V) (y j l : ℕ) : Prop :=
  ∃ (S : Finset (Device G X y)) (F Q A : Finset V) (x z : V),
    S.card + j = y ^ 250 ∧ F.card ≤ 2 * j * y ^ 60 ∧ Layout S F Q A ∧
    Arm G X y x Q (y ^ 700) ∧ Arm G X y z A (y ^ 1000) ∧ Track G F x z l j

private theorem start (h : Minimal G X N D e) (s : Scale N X.card D e) :
    ∃ l, 1 ≤ l ∧ l ≤ s.y ^ 60 ∧ OpenChain G X s.y 1 l := by
  classical
  have hy := s.big
  have hp : 0 < s.y := by omega
  obtain ⟨S, hs, fresh⟩ := h.family s
  obtain ⟨g, hg⟩ := card_pos.mp (show 0 < S.card by rw [hs]; positivity)
  obtain ⟨A, hA, ea, hr⟩ := g.first.trim (show 0 < s.y ^ 700 by positivity)
    ((Nat.pow_le_pow_right hp (by decide : 700 ≤ 1000)).trans_eq g.sizeA.symm)
  let Q := A.erase g.a
  have hQ : Q ⊆ g.incoming := erase_subset_erase _ hA
  have h10 := Nat.pow_le_pow_right hp (by decide : 10 ≤ 60)
  have sub : g.C ∪ Q ∪ g.outgoing ⊆ g.body := union_subset
    (union_subset subset_union_left (hQ.trans (subset_union_left.trans subset_union_right)))
    (subset_union_right.trans subset_union_right)
  refine ⟨g.k, g.switch.pos, g.cost.trans h10, S.erase g, g.C, Q, g.outgoing, g.a, g.b,
    (card_erase_add_one hg).trans hs, by have := g.small.trans h10; omega,
    ⟨⟨?_, ?_⟩, g.clear.symm.mono_right (hQ.trans subset_union_left),
      g.clear.symm.mono_right subset_union_right, g.apart.mono_left hQ⟩,
    ⟨hQ.trans g.enter.sub, notMem_erase _ _, ?_, ?_⟩, g.leave, track g.switch⟩
  · exact fun u hu v hv => fresh.pair u (mem_erase.mp hu).2 v (mem_erase.mp hv).2
  · intro u hu
    exact (fresh.pair u (mem_erase.mp hu).2 g hg (mem_erase.mp hu).1).mono_right sub
  · rw [show Q = A.erase g.a from rfl, card_erase_of_mem hr.1, ea]
  · rw [show Q = A.erase g.a from rfl, insert_erase hr.1]; exact hr

private theorem advance (h : Minimal G X N D e) (s : Scale N X.card D e)
    (p : OpenChain G X s.y j l) (hj : j < s.y ^ 250) :
    ∃ m, l < m ∧ m ≤ l + s.y ^ 60 ∧ OpenChain G X s.y (j + 1) m := by
  obtain ⟨S, F, Q, A, x, z, count, size, layout, q, a, tr⟩ := p
  obtain ⟨g, T, M, i, ct, hi, cost, hm, part, fm, dis, next⟩ := h.extend_link s layout a
    (size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj.le)))
    (by rw [q.size]; omega) (by omega) (card_pos.mp (by omega))
  refine ⟨l + (i + g.k), by omega, by omega, T, F ∪ M ∪ g.C, Q, g.outgoing, x, g.b,
    by omega, ?_, next, q, g.leave, tr.extend part g.switch fm dis⟩
  have hy := s.big
  have := g.small.trans (Nat.pow_le_pow_right (show 0 < s.y by omega) (by decide : 10 ≤ 60))
  have := card_union_le F M
  have := card_union_le (F ∪ M) g.C
  rw [Nat.left_distrib, mul_one, Nat.right_distrib]
  omega

private theorem cross {P R : ℕ} {W : ℕ → ℕ → Prop}
    (hr : 0 < R) (hp : 10 * R ^ 2 ≤ P) (init : ∃ l, 1 ≤ l ∧ l ≤ R ∧ W 1 l)
    (step : ∀ {j l}, W j l → j < P → ∃ m, l < m ∧ m ≤ l + R ∧ W (j + 1) m) :
    ∃ j l, W j l ∧ l + 2 * R ≤ P ∧ P ≤ l + 3 * R ∧ 3 * R ≤ 2 * j := by
  have small : 3 * R ≤ P := by nlinarith
  have aux (b j l : ℕ) (p : W j l) (hj : j ≤ l) (hl : l ≤ j * R)
      (hu : l + 2 * R ≤ P) (hb : P ≤ l + b) :
      ∃ j l, W j l ∧ l + 2 * R ≤ P ∧ P ≤ l + 3 * R ∧ 3 * R ≤ 2 * j := by
    induction b generalizing j l with
    | zero => omega
    | succ b ih =>
      by_cases stop : P ≤ l + 3 * R
      · refine ⟨j, l, p, hu, stop, ?_⟩
        by_contra! bad
        nlinarith
      obtain ⟨m, hm, bound, q⟩ := step p (by omega)
      exact ih (j + 1) m q (by omega) (by rw [add_mul, one_mul]; omega) (by omega) (by omega)
  obtain ⟨l, hl, hu, p⟩ := init
  exact aux P 1 l p hl (by simpa) (by omega) (by omega)

private theorem finish (h : Minimal G X N D e) (s : Scale N X.card D e)
    (p : OpenChain G X s.y j l) : ∃ i ≤ s.y ^ 60, ∀ t ≤ j, Circuit G (l + i + 2 * t) := by
  obtain ⟨S, F, Q, A, x, z, count, size, layout, q, a, tr⟩ := p
  have hy := s.big
  have hp : 0 < s.y := by omega
  have budget : (F.card : ℝ) ≤ s.c * ((s.y ^ 700 - 1 : ℕ) : ℝ) ^ e / 2 := by
    apply le_trans _ s.budgets.2
    exact Nat.cast_le.mpr (size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
      (by omega))))
  have pos : 0 < s.y ^ 700 - 1 := by
    have := Nat.le_self_pow (by decide : 700 ≠ 0) s.y
    omega
  have hA : A ⊆ X \ F := fun _ g => mem_sdiff.mpr ⟨a.sub g, Finset.disjoint_right.mp layout.fa g⟩
  have hQ : Q ⊆ X \ F := fun _ g => mem_sdiff.mpr ⟨q.sub g, Finset.disjoint_right.mp layout.fq g⟩
  obtain ⟨u, hu, v, hv, k, hk, mid⟩ := h.link s pos
    (by rw [a.size]; exact Nat.sub_le_sub_right (Nat.pow_le_pow_right hp (by decide)) 1)
    q.size.ge hA hQ layout.qa.symm budget
  obtain ⟨L, hL, i, hi, -, -, route⟩ := join_arms a q hu hv layout.qa.symm
    (Finset.disjoint_left.mpr fun _ g => (mem_sdiff.mp g).2) mid hk
  have dis : Disjoint F L := by
    refine (Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨layout.fa, layout.fq⟩, ?_⟩).mono_right hL
    exact Finset.disjoint_right.mpr fun _ g => (mem_sdiff.mp (mem_sdiff.mp g).1).2
  have bound := Nat.mul_le_mul_left (s.y ^ 30) (by omega : 9 ≤ s.y)
  rw [← pow_succ] at bound
  have := bound.trans (Nat.pow_le_pow_right hp (by decide : 31 ≤ 60))
  have := Nat.pow_le_pow_right hp (by decide : 10 ≤ 30)
  exact ⟨i, by omega, tr.close route dis⟩

omit [DecidableEq V] in
private theorem impossible (h : Minimal G X N D e) (s : Scale N X.card D e) : False := by
  classical
  have hy := s.big
  have hp : 0 < s.y := by omega
  have room : 10 * (s.y ^ 60) ^ 2 ≤ s.y ^ 250 := by
    rw [← pow_mul, mul_comm]
    apply (Nat.mul_le_mul_left _ (by omega : 10 ≤ s.y)).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (by decide)
  obtain ⟨j, l, p, hlo, hhi, hj⟩ := cross (by positivity) room (start h s) (advance h s)
  obtain ⟨i, hi, cycles⟩ := finish h s p
  obtain ⟨d, hd⟩ := h.colored
  have he : Even (l + i) := by simpa using (cycles 0 (Nat.zero_le j)).even d hd
  obtain ⟨k, hk, hyk⟩ := s.dyadic
  have kpos : 0 < k := by
    by_contra! g
    rw [Nat.eq_zero_of_le_zero g, pow_zero] at hyk
    omega
  have hy' : s.y ^ 250 = 2 ^ (k * 250) := by rw [hyk, pow_mul]
  have target : Even (s.y ^ 250) := by
    rw [hy']
    exact (even_two (α := ℕ)).pow_of_ne_zero (by positivity)
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := target
  apply h.free (k * 250) (by omega)
  rw [← hy', show s.y ^ 250 = l + i + 2 * (b - a) by omega]
  exact cycles _ (by omega)

omit [DecidableEq V] in
/-- For each fixed vertex universe and cutoff `N`, the number of ordered adjacent pairs
on every finite vertex set of a two-colorable graph satisfying `Avoids G N` is bounded
linearly in its cardinality. Avoidance uses `Circuit`, including two-step returns if
`N ≤ 1`. -/
theorem linear_bound (N : ℕ) : ∃ D : ℕ, ∀ {V : Type u} (G : SimpleGraph V) (X : Finset V),
    (∃ d : V → Bool, ∀ u v, G.Adj u v → d u ≠ d v) → Avoids G N → size G X ≤ D * X.card := by
  obtain ⟨a, D, ha, ha', -, hs⟩ := exists_scale N
  have all (n : ℕ) : ∀ {V : Type u} (G : SimpleGraph V) (X : Finset V), X.card = n →
      (∃ d : V → Bool, ∀ u v, G.Adj u v → d u ≠ d v) → Avoids G N → Bound G X D a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro V G X hn hc hf
      by_contra bad
      obtain ⟨s⟩ := hs X.card (violation_order bad ha ha')
      refine impossible ⟨hc, hf, bad, ?_⟩ s
      intro A F S d hd hF hsmall
      exact ih S.card (by omega) F S rfl ⟨d, hd⟩ hF
  refine ⟨D, fun {V} G X hc hf => ?_⟩
  have hb := all X.card G X rfl hc hf
  have h : (size G X : ℝ) ≤ D * (X.card : ℝ) := le_trans hb
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg _))
  exact_mod_cast h

end MathlibExt.GraphTheory.PowerCycle
