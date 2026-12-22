/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion

/-!
# Comparing consecutive Hofstadter image lengths

For `k ≥ 1`, `n ≥ 1` and `j ≤ k`, this module proves `hofL_succ_comparison`: the
image length and top-letter count decrease from `k` to `k + 1`, while the `j`th iterate
of `hofL k` is strictly below the `(j + 1)`st iterate of `hofL (k + 1)`.
The proof uses the existing comparison for `k ≥ 2`, treats `k = 1` using the length
and inverse identities, and obtains the count inequality from the length formula.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3
(arXiv:2410.00529; TeX source read for the definitions), Theorem 20
(`jis-2026-26.3.3-thm-20`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Comparing $L_k$ with $L_{k+1}$.** Let $x_k[0]\,x_k[1] \cdots$ be the fixed point,
beginning with $k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every other
letter $i$ to $i + 1$, let $L_k(n)$ be the length of the word $\tau_k(x_k[0] \cdots x_k[n-1])$,
write $L_k^j$ for the $j$-fold iterate of $L_k$, and let $C_k^{(=k)}(n)$ be the number of
indices $i < n$ with $x_k[i] = k$. For all $k \ge 1$, $n \ge 1$ and $j$ with $0 \le j \le k$:
$L_{k+1}(n) \le L_k(n)$, $C_{k+1}^{(=k+1)}(n) \le C_k^{(=k)}(n)$, and
$L_k^j(n) < L_{k+1}^{j+1}(n)$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Theorem 20 (`jis-2026-26.3.3-thm-20`). -/
public theorem hofL_succ_comparison {k n j : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hj : j ≤ k) :
    hofL (k + 1) n ≤ hofL k n ∧ hofCount (k + 1) (· = k + 1) n ≤ hofCount k (· = k) n ∧
      (hofL k)^[j] n < (hofL (k + 1))^[j + 1] n
    := by
  have hk' : 1 ≤ k + 1 := hk.trans (Nat.le_succ k)
  have hL : hofL (k + 1) n ≤ hofL k n := by
    simpa only [Function.iterate_one] using hofL_iterate_succ_le hk 1 n
  have hcount : hofCount (k + 1) (· = k + 1) n ≤ hofCount k (· = k) n := by
    simpa only [(hofL_eq_add_hofCount hk' n).1, (hofL_eq_add_hofCount hk n).1,
      Nat.add_le_add_iff_left] using hL
  refine ⟨hL, hcount, ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk₂
  · have hL₂ (m : ℕ) : hofL 2 m = m + hofstadterF 2 m := by
      simpa only [Nat.reduceSub, Function.iterate_one] using
        (hofL_eq_add_hofCount (by decide : 1 ≤ 2) m).2
    have hpos : 1 ≤ hofstadterF 2 n := by
      simpa only [Function.iterate_one] using
        (hofstadterF_iterate_basic (j := 1) le_rfl hk').2.2.1 n hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [Function.iterate_zero_apply, Function.iterate_one, hL₂]
      omega
    · have hL₁ : hofL 1 n = n + n := (hofL_eq_add_hofCount le_rfl n).2
      have hinv : hofstadterF 2 (hofL 2 n) = n := by
        simpa only [Function.iterate_one] using (hofstadterF_hofL_galoisInsertion hk' 1).2 n
      rw [Function.iterate_one, Function.iterate_succ_apply, Function.iterate_one,
        hL₁, hL₂ (hofL 2 n), hinv, hL₂ n]
      omega
  · exact (hofstadter_image_length_succ_comparison hk₂ n).2 j hj hn

end

end MetaMathlibExt
