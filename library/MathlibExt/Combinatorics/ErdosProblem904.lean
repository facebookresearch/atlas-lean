/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/904.lean` (google-deepmind/formal-conjectures, commit
4e69891d4cf600e72107fb8a41927fa323465f5d):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

/-!
# Erdős problem 904

`MathlibExt.Combinatorics.ErdosProblem904Wanted.conjecture_holds`: for `2 ≤ r ≤ n`, every
graph on `n` vertices with `m` edges, where `m` is at least the Turán number `t_r(n)`, has an
`r`-clique whose average degree is at least `2m/n`, the average degree of the whole graph.
This is due to Bollobás and Nikiforov, *Electron. J. Combin.* 12 (2005), N21.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosProblem904Wanted

/-- The fixed number of vertices `n` of the graph. -/
abbrev n (V : Type*) [Fintype V] : ℕ := Fintype.card V

/-- The Turán number: edges of the Turán graph `T(n, r)`. -/
abbrev turanNumber (n r : ℕ) : ℕ := (SimpleGraph.turanGraph n r).edgeFinset.card

/-- Dense graphs hold high-degree `r`-cliques. -/
def conjecture : Prop :=
  ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (_hr : r ∈ Set.Icc 2 (n V)) (_hm : turanNumber (n V) r ≤ G.edgeFinset.card),
    ∃ s, G.IsNClique r s ∧ 2 * r * G.edgeFinset.card ≤ n V * ∑ v ∈ s, G.degree v

section Helpers

open Finset

private lemma twice_choose (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]
  cases a <;> simp
  grind

-- Evaluate the deficit of the balanced graph by adding one vertex to each part.
private lemma balanced {t r : ℕ} (ht : t < r) (hr : 0 < r) (q : ℕ) :
    let m := t + r * q
    m * m + r * (q * (q + 1)) =
      2 * SimpleGraph.turanNumber m r + (2 * q + 1) * m := by
  induction q with
  | zero =>
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
    rw [SimpleGraph.turanNumber_eq, Nat.mod_eq_of_lt ht, Nat.sub_self, zero_mul,
      Nat.zero_div, zero_add]
    exact (twice_choose t).symm
  | succ q ih =>
    dsimp only at ih ⊢
    rw [Nat.mul_succ r q, ← add_assoc, SimpleGraph.turanNumber_add]
    have h := twice_choose r
    have he : r - 1 + 1 = r := by omega
    grind

private lemma tangent (q a : ℕ) :
    (2 * q + 1) * a ≤ a * a + q * (q + 1) := by
  rcases le_or_gt a q with h | h
  · nlinarith
  · nlinarith [Nat.succ_le_of_lt h]

-- Prepending the smallest deficit preserves the comparison of averages.
private lemma averages {b m k s d : ℕ} (h₁ : k * b ≤ s) (h₂ : s ≤ m)
    (h₃ : m * s ≤ k * d) (h₄ : m * b ≤ d) :
    (m + b) * (b + s) ≤ (k + 1) * (b * b + d) := by
  by_cases hk : k = 0
  · subst k
    simp only [zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at h₃
    rcases h₃ with h | h
    · subst m
      simp only [nonpos_iff_eq_zero] at h₂
      subst s
      simp
    · subst s
      nlinarith
  have aux : m * b + b * s ≤ d + k * b * b := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hk)
    nlinarith [Nat.mul_le_mul_left (k * b) h₁, Nat.mul_le_mul_left s (h₁.trans h₂),
      Nat.mul_le_mul_left (k * b) (h₁.trans h₂)]
  nlinarith

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def cost (v : V) := n V - G.degree v

private lemma min_sum {a : ℕ} {u : Finset V} (h : ∀ v ∈ u, a ≤ cost G v) :
    u.card * a ≤ ∑ v ∈ u, cost G v := by
  simpa using sum_le_sum h

private lemma greedy {q : ℕ} (hq : 0 < q) (k : ℕ) (u : Finset V)
    (hd : (∑ v ∈ u, cost G v) + k * (q * (q + 1)) ≤ (2 * q + 1) * u.card) :
    ∃ s ⊆ u, G.IsNClique k s ∧ (∑ v ∈ s, cost G v) ≤ u.card ∧
      u.card * (∑ v ∈ s, cost G v) ≤ k * ∑ v ∈ u, cost G v := by
  classical
  induction k generalizing u with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    have hp : 0 < q * (q + 1) := Nat.mul_pos hq (by omega)
    have hu : u.Nonempty := by
      apply card_pos.mp
      by_contra! h
      rw [show u.card = 0 by omega, mul_zero, Nat.succ_mul] at hd
      omega
    obtain ⟨x, hx, hmin⟩ := exists_min_image u (cost G) hu
    let b := cost G x
    have hb : b ≤ u.card := by
      by_contra! h
      have hsum := min_sum G hmin
      change u.card * b ≤ _ at hsum
      rw [Nat.succ_mul] at hd
      nlinarith [tangent q u.card, Nat.mul_lt_mul_of_pos_left h (card_pos.mpr hu)]
    have hsize : u.card - b ≤ (u ∩ G.neighborFinset x).card := by
      have hc := card_le_univ (u ∪ G.neighborFinset x)
      have he := card_union_add_card_inter u (G.neighborFinset x)
      rw [G.card_neighborFinset_eq_degree] at he
      unfold b cost n
      omega
    obtain ⟨w, hw, hwc⟩ := exists_subset_card_eq hsize
    have hwu := hw.trans inter_subset_left
    have he : u.card = w.card + b := by omega
    have hrem : (u \ w).card = b := by
      have := card_sdiff_add_card_eq_card hwu
      omega
    have hbound : b * b + (∑ v ∈ w, cost G v) ≤ ∑ v ∈ u, cost G v := by
      rw [← sum_sdiff hwu]
      apply Nat.add_le_add_right
      have h := min_sum G (a := b) (u := u \ w) (fun v hv => hmin v (mem_sdiff.mp hv).1)
      rwa [hrem] at h
    have hd' : (∑ v ∈ w, cost G v) + k * (q * (q + 1)) ≤ (2 * q + 1) * w.card := by
      rw [he, mul_add _ w.card b, Nat.succ_mul k] at hd
      have := tangent q b
      omega
    obtain ⟨s, hs, hc, hsmall, havg⟩ := ih w hd'
    have hadj : ∀ v ∈ s, G.Adj x v := fun v hv =>
      (G.mem_neighborFinset x v).mp (mem_inter.mp (hw (hs hv))).2
    refine ⟨insert x s, insert_subset hx (hs.trans hwu), hc.insert hadj, ?_⟩
    rw [sum_insert (fun h => (hadj x h).ne rfl), he]
    have hlow : k * b ≤ ∑ v ∈ s, cost G v := by
      rw [← hc.2]
      exact min_sum G fun v hv => hmin v (hwu (hs hv))
    exact ⟨by unfold b at *; omega, (averages hlow hsmall havg
      (min_sum G fun v hv => hmin v (hwu hv))).trans (Nat.mul_le_mul_left _ hbound)⟩

end Helpers

/--
Resolved true: Bollobas-Nikiforov (EJC 12 (2005) N21) abstract: for every r>=2, if m>=t_r(n)
then some r-clique has degree sum >= 2rm/n. Lean uses Mathlib turanGraph n r (r parts, so
t_r(n)) and r in [2,n] (r>n is forced out since T(n,r)=K_n has no r-clique). The pinned plby
Lean file proves erdos904 for r in [1,n], which implies the local target. Polarity holds; data
targets n and turanNumber move as definitions. This records external mathematics; no external
Lean proof was replayed or imported by this migration. Source: B. Bollobas and V. Nikiforov, The
Sum of Degrees in Cliques, Electron. J. Combin. 12 (2005) N21, https://doi.org/10.37236/1988;
plby/lean-proofs Erdos904.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.29.1/ErdosProblems/Erdos904.lean;
Erdos Problems #904, https://www.erdosproblems.com/904. Moved from
`OpenConjectures/Combinatorics/ErdosProblem904`.
-/
public theorem conjecture_holds : conjecture
    := by
  intro V inst G dec r hr hm
  obtain ⟨hr, hn⟩ := hr
  have hp : 0 < r := by omega
  have hq := Nat.div_pos hn hp
  have he := balanced (Nat.mod_lt (n V) hp) hp (n V / r)
  dsimp only at he
  rw [Nat.mod_add_div] at he
  change SimpleGraph.turanNumber (n V) r ≤ _ at hm
  have totals (s : Finset V) :
      (∑ v ∈ s, cost G v) + (∑ v ∈ s, G.degree v) = s.card * n V := by
    rw [← Finset.sum_add_distrib]
    have hc (v : V) : cost G v + G.degree v = n V :=
      Nat.sub_add_cancel (G.degree_lt_card_verts v).le
    simp [hc]
  have ht := totals Finset.univ
  rw [G.sum_degrees_eq_twice_card_edges, Finset.card_univ] at ht
  change _ + _ = n V * n V at ht
  obtain ⟨s, -, hs, -, havg⟩ := greedy G hq r Finset.univ (by
    rw [Finset.card_univ]
    change _ ≤ _ * n V
    omega)
  rw [Finset.card_univ] at havg
  have h := totals s
  rw [hs.2] at h
  refine ⟨s, hs, ?_⟩
  unfold n at *
  nlinarith [congrArg (fun a => Fintype.card V * a) h, congrArg (fun a => r * a) ht]

end MathlibExt.Combinatorics.ErdosProblem904Wanted
