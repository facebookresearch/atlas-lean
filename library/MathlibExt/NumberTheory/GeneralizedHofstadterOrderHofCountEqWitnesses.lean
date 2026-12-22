/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic
import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion
import MathlibExt.NumberTheory.GeneralizedHofstadterIterateCounts

/-!
# Witnesses for unordered letter counts in generalized Hofstadter words

This module states two explicit prefix lengths where the strict ordering of the counts
of a letter reverses between consecutive alphabet sizes, under `3 ≤ i < k`.

Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 27 (`jis-2026-26.3.3-prop-27`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Witnesses that the letter counts of $x_k$ and $x_{k+1}$ are not ordered.** For a natural
number $k$, let $\tau_k$ be the substitution sending the letter $k$ to $k\,1$ and every other
letter $a$ to $a + 1$, let $x_k = x_k[0]\,x_k[1] \cdots$ be its fixed point beginning with $k$,
let $C_k^{(=i)}(n)$ be the number of indices $j < n$ with $x_k[j] = i$, let $L_k(n)$ be the
length of the word $\tau_k(x_k[0] \cdots x_k[n-1])$, and write $L_k^j$ for the $j$-fold iterate
of $L_k$. For all natural numbers $i$ and $k$ with $3 \le i < k$, put $n = i + L_k^{2k+2}(1)$
and $m = i + L_{k+1}^{k+i}(1)$. Then $C_k^{(=i)}(n) < C_{k+1}^{(=i)}(n)$ and
$C_{k+1}^{(=i)}(m) < C_k^{(=i)}(m)$, so for these letters $i$ the letter counts of $x_k$ and
$x_{k+1}$ are not ordered.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 27 (`jis-2026-26.3.3-prop-27`). -/
public theorem hofCount_eq_witnesses {i k : ℕ} (hi : 3 ≤ i) (hik : i < k) :
    hofCount k (· = i) (i + (hofL k)^[2 * k + 2] 1) <
        hofCount (k + 1) (· = i) (i + (hofL k)^[2 * k + 2] 1) ∧
      hofCount (k + 1) (· = i) (i + (hofL (k + 1))^[k + i] 1) <
        hofCount k (· = i) (i + (hofL (k + 1))^[k + i] 1)
    := by
  have hk : 1 ≤ k := by omega
  have hk' : 1 ≤ k + 1 := by omega
  have hi' : 1 ≤ i := by omega
  have hik' : i < k + 1 := by omega
  rw [Nat.add_comm i ((hofL k)^[2 * k + 2] 1),
    Nat.add_comm i ((hofL (k + 1))^[k + i] 1),
    ← (hofstadterF_iterate_eq_hofCount hk ((hofL k)^[2 * k + 2] 1)).2.2 i hi' hik,
    ← (hofstadterF_iterate_eq_hofCount hk' ((hofL k)^[2 * k + 2] 1)).2.2 i hi' hik',
    ← (hofstadterF_iterate_eq_hofCount hk' ((hofL (k + 1))^[k + i] 1)).2.2 i hi' hik',
    ← (hofstadterF_iterate_eq_hofCount hk ((hofL (k + 1))^[k + i] 1)).2.2 i hi' hik,
    show k + 1 + i - 1 = k + i by omega]
  constructor
  · have hsmall := (hofL_iterate_basic hk (k - i + 3)).2.2.2.1 (by omega)
    have hsmall' := (hofL_iterate_basic hk' (k - i + 3)).2.2.2.1 (by omega)
    have hcompose : (hofL k)^[k + i - 1] ((hofL k)^[k - i + 3] 1) =
        (hofL k)^[2 * k + 2] 1 := by
      rw [← Function.iterate_add_apply, show k + i - 1 + (k - i + 3) = 2 * k + 2 by omega]
    have hlt : (hofL (k + 1))^[k + i] ((hofL k)^[k - i + 3] 1) <
        (hofL k)^[k + i - 1] ((hofL k)^[k - i + 3] 1) := by
      rw [hcompose, hsmall.trans hsmall'.symm, ← Function.iterate_add_apply,
        show k + i + (k - i + 3) = 2 * k + 3 by omega]
      exact (hofL_iterate_one_succ_sub hk).2.2.2 (2 * k + 2) le_rfl
    simpa only [hcompose] using
      ((hofL_iterate_le_iff_hofstadterF_iterate_le hk' hk (k + i) (k + i - 1)).2
        ((hofL k)^[k - i + 3] 1)).2.1.mp hlt
  · have hdiff := (hofL_iterate_one_succ_sub hk).1 (k + i - 1) (by omega)
    rw [show k + i - 1 + 1 = k + i by omega] at hdiff
    have hlt : (hofL k)^[k + i - 1] 1 < (hofL (k + 1))^[k + i] 1 := by omega
    exact ((hofL_iterate_le_iff_hofstadterF_iterate_le hk hk' (k + i - 1) (k + i)).2
      1).2.1.mp hlt


end

end MetaMathlibExt
