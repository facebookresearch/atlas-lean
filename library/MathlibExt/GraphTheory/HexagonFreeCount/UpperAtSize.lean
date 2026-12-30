/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HexagonFreeCount.WalkUpper
public import MathlibExt.GraphTheory.HexagonFreeCount.WalkLower
public import MathlibExt.GraphTheory.HexagonFreeCount.Trim
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The extremal number at affine sizes

Degree trimming and the two walk estimates yield a cubic inequality for the edge count. Its
leading term gives a strict separation from the matching-blowup exponent.
-/

public section

open Finset SimpleGraph
namespace MathlibExt.GraphTheory.HexagonFreeCount

private theorem cubic_bound {r x : ℕ} (hr : 1000000 ≤ r)
    (h : x ^ 3 ≤ 536870912 * r ^ 24 + 467927040 * r ^ 15 * x) : x ≤ 815 * r ^ 8 := by
  by_contra! hbig
  have ht2 := Nat.pow_le_pow_left hbig.le 2
  have ht3 := Nat.pow_le_pow_left hbig.le 3
  have c : 1000 * 467927040 ≤ 664225 * r := by omega
  have lin : 1000 * 467927040 * r ^ 15 ≤ x ^ 2 := calc
    _ ≤ (664225 * r) * r ^ 15 := Nat.mul_le_mul_right _ c
    _ = (815 * r ^ 8)^2 := by ring
    _ ≤ _ := ht2
  have cost := Nat.mul_le_mul_right x lin
  have pos : 0 < r ^ 24 := Nat.pow_pos (by omega)
  nlinarith only [ht3, h, cost, pos]

open Classical in
private theorem bounded_at_size {V : Type*} [Fintype V] (G : SimpleGraph V)
    (free : (cycleGraph 6).Free G) {r : ℕ} (hr : 1000000 ≤ r)
    (hn : Fintype.card V = 128 * r ^ 6) : 2 * G.edgeFinset.card ≤ 816 * r ^ 8 := by
  classical
  have hr1 : 1 ≤ r ^ 3 := Nat.pow_pos (by omega)
  have hr6 : 0 < r ^ 6 := Nat.pow_pos (by omega)
  have hn2 : 2 ≤ Fintype.card V := by rw [hn]; omega
  have hab : 4 * Fintype.card V < (32*r^3) * (32*r^3) * 1 := by rw [hn]; nlinarith only [hr6]
  obtain ⟨H, hHG, hd, lost⟩ := bounded_degree_subgraph free hn2 hab
  have freeH : (cycleGraph 6).Free H := fun h => free (h.mono_right hHG)
  let x := 2 * H.edgeFinset.card
  have hd' : ∀ v, H.degree v ≤ 280 * r ^ 3 := fun v => by have h := hd v; omega
  have lo := walks_lower H (by omega)
  have up := walks_upper H freeH hn2 hd'
  have tri : x ^ 3 ≤ (Fintype.card V)^2 * (2*(Fintype.card V)^2 + 102*(280*r^3)*x) :=
    lo.trans (Nat.mul_le_mul_left _ up)
  rw [hn] at tri lost
  have hx := cubic_bound hr (x := x) (by convert tri using 1; ring)
  have hr2 : 6144 ≤ r^2 := (by nlinarith only [Nat.pow_le_pow_left hr 2] : (6144:ℕ) ≤ r^2)
  have small : 6144 * r^6 ≤ r^8 := by
    calc
      _ ≤ r^2 * r^6 := Nat.mul_le_mul_right _ hr2
      _ = _ := by ring
  dsimp [x] at hx
  omega

/-- **Hexagon extremal bound at affine sizes.** For $q=2^{2m+1}$ with $2^m\ge 10^6$, twice
the extremal number of the hexagon on $16q^3$ vertices is at most $51q^4$. -/
theorem extremal_at_affine_size {m : ℕ} (hm : 1000000 ≤ 2 ^ m) : let q := 2 ^ (2 * m + 1);
    2 * extremalNumber (16*q^3) (cycleGraph 6) ≤ 51*q^4 := by
  classical
  intro q
  let r := 2^m
  have hq : q = 2*r^2 := by dsimp [q,r]; rw [pow_succ, Nat.mul_comm 2 m, pow_mul, mul_comm]
  have hn : 16*q^3 = 128*r^6 := by rw [hq]; ring
  have he : extremalNumber (16*q^3) (cycleGraph 6) ≤ 408*r^8 := by
    rw [← Fintype.card_fin (16*q^3), extremalNumber_le_iff]
    intro G instAdj hG
    have h := bounded_at_size G (r := r) hG hm (by simpa only [Fintype.card_fin] using hn)
    simp only [edgeFinset_card, Fintype.card_eq_nat_card] at h ⊢
    omega
  rw [hq] at he ⊢
  calc
    _ ≤ 2 * (408*r^8) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

end MathlibExt.GraphTheory.HexagonFreeCount
