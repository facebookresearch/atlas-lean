/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-!
# Nonsquare products in a short progression of odd integers
-/

namespace MathlibExt.NumberTheory

/-- For an odd integer $m \ge 197$, an even integer $2 \le t \le 60$ and integers
$1 \le i < j \le t/2$, the product $(m+2i)(m+2j)$ is not an integer square.

Evenness of $t$ makes $t/2$ exact. The proof needs only the upper bound on $t$
once the indices are given. For $t=2$ there is no admissible pair.

Source: Ankita Jindal, Shanta Laishram and Ritumoni Sarma, "Irreducibility and Galois groups
of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$", Journal of Number Theory 183 (2018),
388–406, doi:10.1016/j.jnt.2017.08.003;
arXiv:1901.01071v1, Lemma 3.8 and its proof, p. 9 (not read; unverified). -/
public theorem not_isSquare_mul_of_short_odd_progression {m t i j : ℤ}
    (hm : 197 ≤ m) (hodd : Odd m) (_ht : Even t) (_htlo : 2 ≤ t) (hthi : t ≤ 60)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ t / 2) :
    ¬ IsSquare ((m + 2 * i) * (m + 2 * j)) := by
  intro h
  obtain ⟨z, hz⟩ := h.exists_sq
  let x := m + 2 * i
  let d := j - i
  have hx : 199 ≤ x := by omega
  have hd : 1 ≤ d := by omega
  have hb : d ≤ 29 := by omega
  have hsq : |z| ^ 2 = x * (x + 2 * d) := by
    rw [sq_abs, ← hz, show x + 2 * d = m + 2 * j by omega]
  have hlo : x + d - 2 < |z| := by
    apply (sq_lt_sq₀ (show 0 ≤ x + d - 2 by omega) (abs_nonneg z)).mp
    nlinarith only [hsq, hx, hb, mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ 29 - d by omega)]
  have hhi : |z| < x + d := by
    apply (sq_lt_sq₀ (abs_nonneg z) (show 0 ≤ x + d by omega)).mp
    nlinarith only [hsq, sq_pos_of_pos (show 0 < d by omega)]
  rw [show |z| = x + d - 1 by omega] at hsq
  have heq : (d - 1) ^ 2 = 2 * x := by nlinarith only [hsq]
  have hmod := Int.sq_emod_four (d - 1)
  rw [heq] at hmod
  rw [Int.odd_iff] at hodd
  omega

end MathlibExt.NumberTheory
