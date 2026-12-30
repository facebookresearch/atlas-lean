/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

/-! # Minimal lattice-walk counts are binomial coefficients
-/

/-- Auxiliary counting lemma: suppose `u v ≤ 1` for every `v`, with equality exactly when `v = c`
or `v = 2`, and suppose `w c = 0` and `w 2 = 1`. Then the sequences `f : Fin n → Fin 3` whose
`u`-coordinate sums to the full length `n` (forcing every entry to be `c` or `2`) and whose
`w`-coordinate sums to `k` (counting the entries equal to `2`) are in bijection with the
`k`-element subsets of `Fin n`, hence number `choose n k`. -/
private theorem lattice_walk_count_aux (n k : ℕ) (c : Fin 3) (u w : Fin 3 → ℕ)
    (hu : ∀ v, u v ≤ 1) (huc : ∀ v, u v = 1 ↔ v = c ∨ v = 2) (hc : w c = 0) (h2 : w 2 = 1) :
    Finset.card (Finset.univ.filter (fun f : Fin n → Fin 3 =>
      (∑ i, u (f i)) = n ∧ (∑ i, w (f i)) = k)) =
    Nat.choose n k := by
  have hc2 : c ≠ 2 := by rintro rfl; omega
  have hsum (f : Fin n → Fin 3) : ∑ i, u (f i) = n ↔ ∀ i, f i = c ∨ f i = 2 := by
    simpa [huc] using Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ => hu (f i)
  have hw (f : Fin n → Fin 3) (hf : ∀ i, f i = c ∨ f i = 2) :
      ∑ i, w (f i) = (Finset.univ.filter (f · = 2)).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by rcases hf i with h | h <;> simp [h, hc, h2, hc2]
  trans (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card
  · refine Finset.card_nbij' (fun f => Finset.univ.filter (f · = 2))
      (fun S i => if i ∈ S then 2 else c) (fun f hf => ?_) (fun S hS => ?_) (fun f hf => ?_)
      (fun S _ => by ext; simp [hc2])
    · obtain ⟨hf, hk⟩ : (∀ i, f i = c ∨ f i = 2) ∧ ∑ i, w (f i) = k := by simpa [hsum] using hf
      simpa [← hw f hf] using hk
    · have hS' (i : Fin n) : (if i ∈ S then 2 else c) = c ∨ (if i ∈ S then 2 else c) = 2 := by
        split_ifs <;> simp
      exact Finset.mem_coe.2 <| Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hsum _).2 hS', by simpa [hw _ hS', hc2] using hS⟩
    · have hf' : ∀ i, f i = c ∨ f i = 2 := by simp_all
      ext1 i
      rcases hf' i with h | h <;> simp [h, hc2]
  · simp

/--
**Minimal lattice walks with unit and diagonal steps.** For all natural numbers $a$ and $b$,
the number of sequences of $\max(a, b)$ steps, each taken from $\{(1,0), (0,1), (1,1)\}$,
whose sum is $(a, b)$ equals $\binom{\max(a, b)}{\min(a, b)}$.

Every walk from the origin to $(a, b)$ with these steps has at least $\max(a, b)$ steps, since
each step raises each coordinate by at most $1$, and walks of exactly that length exist; so the
sequences counted are the minimal-length walks from the origin to $(a, b)$.

Proves `Wanted` entry `minimal_lattice_walk_count`.

Source: Jackson Evoniuk, Steven Klee, and Van Magnan, "Enumerating Minimal
Length Lattice Paths," Journal of Integer Sequences 21 (2018),
Article 18.3.6, Theorem (section Minimal walks for S = {(1,0),(0,1),(1,1)},
label sec2), lines 273–275,
https://cs.uwaterloo.ca/journals/JIS/VOL21/Klee/klee2.tex
-/
theorem minimal_lattice_walk_count (a b : ℕ) :
    Finset.card (Finset.univ.filter (fun f : Fin (max a b) → Fin 3 =>
      (∑ i, (![1, 0, 1] : Fin 3 → ℕ) (f i)) = a ∧
      (∑ i, (![0, 1, 1] : Fin 3 → ℕ) (f i)) = b)) =
    Nat.choose (max a b) (min a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h]
    simpa only [and_comm] using
      lattice_walk_count_aux b a 1 ![0, 1, 1] ![1, 0, 1] (by decide) (by decide) rfl rfl
  · rw [max_eq_left h, min_eq_right h]
    exact lattice_walk_count_aux a b 0 ![1, 0, 1] ![0, 1, 1] (by decide) (by decide) rfl rfl

end MetaMathlibExt
