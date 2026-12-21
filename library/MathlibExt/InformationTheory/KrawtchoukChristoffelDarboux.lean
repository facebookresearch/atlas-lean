/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.BinaryKrawtchouk
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The binary Krawtchouk Christoffel–Darboux kernel -/

@[expose] public section

namespace MathlibExt.InformationTheory

open Finset Polynomial
open Finset.HasAntidiagonal

private noncomputable abbrev K (n : ℕ) (x : ℝ) (k : ℕ) :=
  ((binaryKrawtchouk n k).map (algebraMap ℚ ℝ)).eval x

private noncomputable def bin (x : ℝ) (i : ℕ) := (descPochhammer ℝ i).eval x / i.factorial

private lemma bin_next (x : ℝ) (i : ℕ) :
    (i + 1 : ℝ) * bin x (i + 1) = (x - i) * bin x i := by
  simp only [bin, descPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

private lemma conv (n : ℕ) (x : ℝ) (k : ℕ) : K n x k =
    ∑ p ∈ antidiagonal k, ((-1 : ℝ) ^ p.1 * bin x p.1) * bin (n - x) p.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [K, binaryKrawtchouk, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_comp,
    Polynomial.map_sub, map_C, map_X, descPochhammer_map, eval_finsetSum, eval_mul, eval_C,
    eval_comp, eval_sub, eval_X, map_div₀, map_pow, map_neg, map_one, map_mul, map_natCast, bin]
  apply sum_congr rfl
  intro i hi
  simp only [Polynomial.map_natCast, eval_natCast]
  ring

-- Shift each coordinate of the antidiagonal separately; the discarded endpoints have weight zero.
private lemma shifted (u v : ℕ → ℝ) (k : ℕ) :
    (∑ p ∈ antidiagonal (k + 1), (p.1 : ℝ) * u p.1 * v p.2) =
      ∑ p ∈ antidiagonal k, ((p.1 : ℝ) + 1) * u (p.1 + 1) * v p.2 ∧
    (∑ p ∈ antidiagonal (k + 1), (p.2 : ℝ) * u p.1 * v p.2) =
      ∑ p ∈ antidiagonal k, ((p.2 : ℝ) + 1) * u p.1 * v (p.2 + 1) := by
  constructor
  · rw [Finset.Nat.sum_antidiagonal_succ]; simp
  · rw [Finset.Nat.sum_antidiagonal_succ']; simp

private lemma recurrence (n : ℕ) (x : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * K n x (k + 1) = (n - 2 * x) * K n x k +
      (if k = 0 then 0 else (k - 1 - n : ℝ) * K n x (k - 1)) := by
  let u (i : ℕ) := (-1 : ℝ) ^ i * bin x i
  let v (j : ℕ) := bin (n - x) j
  let d (t : ℕ) := ∑ p ∈ antidiagonal t, ((p.1 : ℝ) - p.2) * (u p.1 * v p.2)
  have hu (i : ℕ) : (i + 1 : ℝ) * u (i + 1) = (i - x) * u i := by
    dsimp [u]; rw [pow_succ]; linear_combination -((-1 : ℝ) ^ i) * bin_next x i
  have hv (j : ℕ) : (j + 1 : ℝ) * v (j + 1) = (n - x - j) * v j := bin_next _ _
  have step (t : ℕ) (s : ℝ) :
      (∑ p ∈ antidiagonal (t + 1), ((p.1 : ℝ) + s * p.2) * (u p.1 * v p.2)) =
        ∑ p ∈ antidiagonal t, ((p.1 - x) + s * (n - x - p.2)) * (u p.1 * v p.2) := by
    simp_rw [show ∀ a b c d : ℝ, (a + s * b) * (c * d) = a*c*d + s * (b*c*d) by intros; ring]
    rw [sum_add_distrib, ← mul_sum, (shifted u v t).1, (shifted u v t).2, mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    linear_combination v p.2 * hu p.1 + s * u p.1 * hv p.2
  have hconv (t : ℕ) : K n x t = ∑ p ∈ antidiagonal t, u p.1 * v p.2 := conv _ _ _
  have hnext : (k + 1 : ℝ) * K n x (k + 1) = (n - 2 * x) * K n x k + d k := by
    rw [hconv, mul_sum]
    calc
      _ = ∑ p ∈ antidiagonal (k + 1), ((p.1 : ℝ) + 1 * p.2) * (u p.1 * v p.2) := by
        refine sum_congr rfl fun p hp => ?_
        have h := mem_antidiagonal.mp hp
        simp only [one_mul, ← Nat.cast_add, h, Nat.cast_succ]
      _ = _ := by
        dsimp only [d]
        rw [step, hconv, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
  rw [hnext]; congr 1
  cases k with
  | zero => simp [d]
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one, Nat.cast_succ,
      add_sub_cancel_right]
    change (∑ p ∈ antidiagonal (j + 1), ((p.1 : ℝ) - p.2) * (u p.1 * v p.2)) = _
    simp_rw [show ∀ a b : ℝ, a - b = a + (-1) * b by intros; ring]
    rw [step, hconv, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have h : (p.1 : ℝ) + p.2 = j := by exact_mod_cast mem_antidiagonal.mp hp
    linear_combination (u p.1 * v p.2) * h

private lemma kernel (n t : ℕ) (ht : t < n) (x y : ℝ) :
    2 * (y - x) * (∑ k ∈ range (t + 1), K n x k * K n y k / n.choose k) =
      (t + 1 : ℝ) * (K n x (t + 1) * K n y t - K n x t * K n y (t + 1)) / n.choose t := by
  induction t with
  | zero =>
    have hx := recurrence n x 0
    have hy := recurrence n y 0
    simp only [Nat.cast_zero, zero_add, one_mul] at hx hy
    simp [hx, hy]; ring
  | succ t ih =>
    have h₀ : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : t ≤ n)).ne'
    have h₁ : (n.choose (t + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht.le).ne'
    have hc : (n.choose (t + 1) : ℝ) * (t + 1) = n.choose t * ((n : ℝ) - t) := by
      rw [← Nat.cast_sub (by omega : t ≤ n)]
      exact_mod_cast Nat.choose_succ_right_eq n t
    have hx := recurrence n x (t + 1)
    have hy := recurrence n y (t + 1)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_one_sub_one, Nat.cast_succ,
      add_sub_cancel_right] at hx hy
    rw [sum_range_succ, mul_add, ih (by omega)]
    push_cast
    field_simp [h₀, h₁]
    linear_combination -(n.choose t : ℝ) * K n y (t + 1) * hx +
      (n.choose t : ℝ) * K n x (t + 1) * hy +
      (K n x (t + 1) * K n y t - K n x t * K n y (t + 1)) * hc

/-- **Christoffel–Darboux formula for binary Krawtchouk polynomials.** For distinct real
arguments $x,y$ and integers $0 ≤ t < n$, the sum of $K_k(x)K_k(y)/\binom{n}{k}$ from
$k=0$ through $t$ equals
$(t + 1)(K_{t+1}(x)K_t(y)-K_t(x)K_{t+1}(y))/(2\binom{n}{t}(y - x))$.
The normalization is $K_k(0)=\binom{n}{k}$.

Sources:
- [R. J. McEliece, E. R. Rodemich, H. Rumsey, Jr. and L. R. Welch, *New upper bounds on the rate
  of a code via the Delsarte–MacWilliams inequalities* (Appendix A, (A.16),
  p. 164)][mceliece1977upperbounds], for this identity, written there as
  $K_{j+1}(x)K_j(y)-K_j(x)K_{j+1}(y) = \frac{2(y-x)}{j+1}\binom{n}{j}\sum_{k=0}^{j}
  K_k(x)K_k(y)/\binom{n}{k}$, for the Krawtchouk polynomials of (A.1) and (A.2), p. 163, with
  $K_j(0)=\binom{n}{j}$ by (A.8), p. 163; the source obtains it from the general
  Christoffel–Darboux formula (A.15), p. 164. The proof here is derived from the three-term
  recurrence $(k+1)K_{k+1}(x) = (n-2x)K_k(x) - (n-k+1)K_{k-1}(x)$, which is (A.13), p. 163.
- [NIST, *Digital Library of Mathematical Functions* ((18.2.12) in §18.2(v), and
  Table 18.19.1)][nist2026dlmf], for the general Christoffel–Darboux formula for $x \ne y$ and
  the orthogonality data of the Krawtchouk polynomials $K_n(x;p,N)$; the binary polynomials here
  are the case $p = 1/2$, $N = n$, multiplied by $\binom{n}{k}$.
- [V. I. Levenshtein, *Krawtchouk polynomials and universal bounds for codes and designs in
  Hamming spaces*][levenshtein1995krawtchouk], for the binary Krawtchouk polynomials and this
  formula (not read; unverified). -/
theorem binaryKrawtchouk_christoffelDarboux {n t : ℕ} (ht : t < n) {x y : ℝ} (hxy : x ≠ y) :
    let K' := fun k : ℕ => (binaryKrawtchouk n k).map (algebraMap ℚ ℝ)
    (∑ k ∈ range (t + 1), (K' k).eval x * (K' k).eval y / n.choose k) =
      ((t + 1 : ℝ) / (2 * n.choose t)) *
        (((K' (t + 1)).eval x * (K' t).eval y - (K' t).eval x * (K' (t + 1)).eval y) /
          (y - x)) := by
  dsimp only
  have h := kernel n t ht x y
  have hc : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ht.le).ne'
  dsimp only [K] at h
  field_simp [hc, sub_ne_zero.mpr hxy.symm] at h ⊢
  linarith only [h]

end MathlibExt.InformationTheory
