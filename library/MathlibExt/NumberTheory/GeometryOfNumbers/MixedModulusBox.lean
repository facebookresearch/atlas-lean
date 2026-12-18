/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Find a short nonzero vector satisfying simultaneous integer congruences

## References

* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §12.2, Theorems 12.3 and 12.7, pp. 68–69.
-/

open Finset

namespace Int

/-- **A mixed-modulus Brauer–Reynolds box.** Let $m$ and $n$ be natural numbers, let
$A=(a_{ij})$ be an $m\times n$ matrix of integers, let $d_1,\dots,d_m$ be positive integers, let
$e_1,\dots,e_n$ be positive real numbers with $d_1\cdots d_m\le e_1\cdots e_n$, and let $k$ be one
of the indices $1,\dots,n$. Then there is a nonzero integer vector $x=(x_1,\dots,x_n)$ with
$\sum_{j=1}^{n}a_{ij}x_j\equiv 0\pmod{d_i}$ for $i=1,\dots,m$, with $|x_k|\le e_k$, and with
$|x_j|<e_j$ for every $j\ne k$.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §12.2, Theorem 12.7 (a form of the Brauer–Reynolds theorem, Theorem 12.3), p. 69. -/
public theorem exists_vector_mixed_congruence_box {m n : ℕ} (A : Fin m → Fin n → ℤ)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (e : Fin n → ℝ) (he : ∀ j, 0 < e j) (k : Fin n)
    (hvol : ∏ i, (d i : ℝ) ≤ ∏ j, e j) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ (∀ i, (d i : ℤ) ∣ ∑ j, A i j * x j) ∧
      (∀ j, |(x j : ℝ)| ≤ e j) ∧ ∀ j, j ≠ k → |(x j : ℝ)| < e j := by
  classical
  let w (j : Fin n) := if j = k then ⌊e j⌋₊ + 1 else ⌈e j⌉₊
  have hw (j) : e j ≤ (w j : ℝ) := by
    by_cases h : j = k
    · simpa [w, h] using (Nat.lt_floor_add_one (e j)).le
    · simpa [w, h] using Nat.le_ceil (e j)
  have hcard : ∏ i, d i < ∏ j, w j := by
    have H := hvol.trans_lt (Finset.prod_lt_prod₀ (fun j _ ↦ he j) (fun j _ ↦ hw j)
      ⟨k, mem_univ _, by simpa [w] using Nat.lt_floor_add_one (e k)⟩)
    simpa only [← Nat.cast_prod, Nat.cast_lt] using H
  let F (u : ∀ j, Fin (w j)) (i : Fin m) : Fin (d i) :=
    ⟨((∑ j, A i j * ((u j : ℕ) : ℤ)) % (d i : ℤ)).toNat, by
      have hpos := hd i
      have h := Int.emod_lt_of_pos (∑ j, A i j * ((u j : ℕ) : ℤ))
        (by exact_mod_cast hd i : 0 < (d i : ℤ))
      omega⟩
  obtain ⟨u,v,huv,hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simpa [Fintype.card_pi] using hcard)
  let x (j : Fin n) : ℤ := (u j : ℕ) - (v j : ℕ)
  have hx (j) : |x j| < (w j : ℤ) := by
    have h₁ := (u j).isLt; have h₂ := (v j).isLt
    change |((u j : ℕ) : ℤ) - ((v j : ℕ) : ℤ)| < _
    rw [abs_lt]; omega
  have hstrict (j) (h : j ≠ k) : |(x j : ℝ)| < e j := by
    have hj : |x j| < (⌈e j⌉₊ : ℤ) := by simpa only [w, ite_eq_right h] using hx j
    have H : |x j| + 1 ≤ (⌈e j⌉₊ : ℤ) := by omega
    have Hᵣ : |(x j : ℝ)| + 1 ≤ (⌈e j⌉₊ : ℝ) := by exact_mod_cast H
    linarith [Nat.ceil_lt_add_one (he j).le]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro H; apply huv; funext j; apply Fin.ext
    have h := congrFun H j; change ((u j : ℕ) : ℤ) - (v j : ℕ) = 0 at h; omega
  · intro i
    have h := congrArg Fin.val (congrFun hF i)
    dsimp [F] at h
    have hp : 0 < (d i : ℤ) := by exact_mod_cast hd i
    have hmod : (∑ j, A i j * ((v j : ℕ) : ℤ)) ≡ ∑ j, A i j * ((u j : ℕ) : ℤ) [ZMOD (d i : ℤ)] := by
      have H := congrArg (fun n : ℕ ↦ (n : ℤ)) h
      unfold Int.ModEq
      simpa only [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')] using H.symm
    simpa [x, mul_sub, sum_sub_distrib] using Int.modEq_iff_dvd.mp hmod
  · intro j; by_cases h : j = k
    · have H := hx j
      simp only [w, ite_eq_left h, Nat.cast_add, Nat.cast_one] at H
      have H₁ : |x j| ≤ (⌊e j⌋₊ : ℤ) := by omega
      exact (by exact_mod_cast H₁ : |(x j : ℝ)| ≤ (⌊e j⌋₊ : ℝ)).trans (Nat.floor_le (he j).le)
    · exact (hstrict j h).le
  · exact hstrict

end Int
