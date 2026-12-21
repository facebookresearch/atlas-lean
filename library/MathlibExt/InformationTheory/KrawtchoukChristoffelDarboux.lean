/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.BinaryKrawtchouk
import MathlibExt.InformationTheory.BinaryKrawtchoukOrthogonality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The binary Krawtchouk Christoffel–Darboux kernel -/

@[expose] public section

namespace MathlibExt.InformationTheory

open Finset Polynomial

private noncomputable abbrev K (n : ℕ) (x : ℝ) (k : ℕ) :=
  ((binaryKrawtchouk n k).map (algebraMap ℚ ℝ)).eval x

private lemma recurrence (n : ℕ) (x : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * K n x (k + 1) = (n - 2 * x) * K n x k +
      (if k = 0 then 0 else (k - 1 - n : ℝ) * K n x (k - 1)) := by
  split_ifs with hk
  · subst k
    simp [K, binaryKrawtchouk_zero, binaryKrawtchouk_one]
  · have h := congrArg (fun p => (p.map (algebraMap ℚ ℝ)).eval x)
      (binaryKrawtchouk_recurrence n (Nat.one_le_iff_ne_zero.mpr hk))
    simp only [map_add, map_sub, map_natCast, map_one, map_X, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_sub, Polynomial.map_natCast, Polynomial.map_ofNat,
      Polynomial.map_one, eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_one,
      eval_X] at h
    linear_combination h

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

/-- **Christoffel–Darboux formula for binary Krawtchouk polynomials.** For words of length $n$,
let $K_k(x)=\sum_{j=0}^{k}(-1)^j\binom{x}{j}\binom{n-x}{k-j}$ be the binary Krawtchouk
polynomial of degree $k$. For distinct real arguments $x,y$ and integers $0 ≤ t < n$, the sum of
$K_k(x)K_k(y)/\binom{n}{k}$ from $k=0$ through $t$ equals
$(t + 1)(K_{t+1}(x)K_t(y)-K_t(x)K_{t+1}(y))/(2\binom{n}{t}(y - x))$.
The normalization is $K_k(0)=\binom{n}{k}$.

Sources:
- [R. J. McEliece, E. R. Rodemich, H. Rumsey, Jr. and L. R. Welch, *New upper bounds on the rate
  of a code via the Delsarte–MacWilliams inequalities* (Appendix A, (A.16),
  p. 164)][mceliece1977upperbounds], for this identity, written there as
  $K_{j+1}(x)K_j(y)-K_j(x)K_{j+1}(y) = \frac{2(y-x)}{j+1}\binom{n}{j}\sum_{k=0}^{j}
  K_k(x)K_k(y)/\binom{n}{k}$, for the Krawtchouk polynomials of (A.1) and (A.3), p. 163, with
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
