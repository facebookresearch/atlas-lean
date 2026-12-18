/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Boolean corners and fixed-length zero sums

## References
* Pete L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 15, §1.3, p. 191.
-/

namespace MetaMathlibExt
open Finset

/-- **Repeated Boolean corners bound the length of sequences with no fixed-length zero sum.**
Let $n\ge2$ and $d\ge1$. Take $n-1$ copies of each of the $2^d$ Boolean corners in
$(\mathbb Z/n\mathbb Z)^d$. No selection of $n$ distinct positions sums to zero.
Conversely, every sequence of length greater than $n^d(n-1)$ has such a selection.
The hypothesis $d\ge1$ follows the source, where $d$ is a positive integer; the proof does
not use it.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 15, §1.3, p. 191, gives the corner construction and attributes the upper bound
to Harborth. -/
public theorem vector_zero_sum_boolean_corner_bounds (n d : ℕ) (hn : 2 ≤ n) (_hd : 1 ≤ d) :
    let I := (Fin d → Bool) × Fin (n - 1)
    let corner (i : I) (j : Fin d) : ZMod n := if i.1 j then 1 else 0
    Fintype.card I = 2 ^ d * (n - 1) ∧
      (∀ S : Finset I, S.card = n → (∑ i ∈ S, corner i) ≠ 0) ∧
      ∀ (m : ℕ) (v : Fin m → Fin d → ZMod n), n ^ d * (n - 1) < m →
        ∃ S : Finset (Fin m), S.card = n ∧ (∑ i ∈ S, v i) = 0 := by
  classical
  let : NeZero n := ⟨by omega⟩
  refine ⟨by simp,?_,?_⟩
  · intro S hs hsum
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have agree (j : Fin d) (x) (hx : x ∈ S) : x.1 j = a.1 j := by
      let B := S.filter (fun i ↦ i.1 j = true)
      have H := congrFun hsum j
      rw [Finset.sum_apply] at H
      change (∑ i ∈ S, if i.1 j = true then 1 else 0 : ZMod n) = 0 at H
      rw [Finset.sum_boole, ZMod.natCast_eq_zero_iff] at H
      change n ∣ B.card at H
      have bound : B.card ≤ n := (Finset.card_le_card (Finset.filter_subset _ _)).trans hs.le
      by_cases hz : B.card = 0
      · have no := Finset.card_filter_eq_zero_iff.mp hz
        have h0 := no x hx; have h1 := no a ha; cases h : x.1 j <;> cases g : a.1 j <;> simp_all
      · have eqn : B.card = S.card := by
          rw [hs]; exact le_antisymm bound (Nat.le_of_dvd (by omega) H)
        have yes := Finset.card_filter_eq_iff.mp eqn; exact (yes x hx).trans (yes a ha).symm
    have small := Fintype.card_le_of_injective (fun x : S ↦ x.val.2) (by
      intro x y h; apply Subtype.ext; apply Prod.ext _ h; funext j
      exact (agree j x.val x.property).trans (agree j y.val y.property).symm)
    simp only [Fintype.card_coe, Fintype.card_fin] at small; omega
  · intro m v h
    obtain ⟨y,hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card v
      (n := n-1) (by simpa [Fintype.card_fun] using h)
    obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq
      (s := univ.filter (fun i ↦ v i = y)) (show n ≤ _ by omega)
    refine ⟨S,hs,?_⟩; funext j; rw [Finset.sum_apply]
    calc (∑ i ∈ S, v i j) = ∑ _i ∈ S, y j := by
           apply Finset.sum_congr rfl; intro i hi
           exact congrFun (Finset.mem_filter.mp (hS hi)).2 j
         _ = 0 := by simp [hs,nsmul_eq_mul]

end MetaMathlibExt
