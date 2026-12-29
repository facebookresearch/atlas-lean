/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.ConsecutiveWeightedZeroSumRingProd
import Mathlib.Order.Nat

/-!
# Consecutive weighted zero sums in a product of modules

For two modules over the same ring and a common weight set, the consecutive weighted zero-sum
constant of the product is at least the product of the two factor constants, provided all three
constants exist.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence of consecutive terms; `C_A(M)` is its least element. -/
local notation "consecutiveSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → R, (∀ i ∈ Finset.Icc s t, a i ∈ A) ∧ ∑ i ∈ Finset.Icc s t, a i • x i = 0}

/-- **Consecutive weighted zero-sum constant of a product of modules.** Let $R$ be a ring and
$A \subseteq R$. For an $R$-module $P$, let $C_A(P)$ be the least positive integer $k$, if one
exists, such that every sequence $x_1, \dots, x_k$ in $P$ has indices $s \le t$ and weights
$a_s, \dots, a_t \in A$ with $a_s x_s + \dots + a_t x_t = 0$. If $M$ and $N$ are $R$-modules
for which $C_A(M)$, $C_A(N)$ and $C_A(M \times N)$ all exist, then
$C_A(M \times N) \ge C_A(M) \, C_A(N)$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 2.4 (`integers-2024-A38-thm-2-4`). -/
public theorem consecutive_prod_ge {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (A : Set R) {cM cN c : ℕ}
    (hM : IsLeast (consecutiveSet R M A) cM) (hN : IsLeast (consecutiveSet R N A) cN)
    (h : IsLeast (consecutiveSet R (M × N) A) c) :
    cM * cN ≤ c := by
  classical
  let lengths := {k : ℕ | 0 < k ∧ ∀ x : Fin k → M × N, ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → R × R, (∀ i ∈ Finset.Icc s t, a i ∈ A ×ˢ A) ∧
      ∑ i ∈ Finset.Icc s t, ((a i).1 • (x i).1, (a i).2 • (x i).2) = 0}
  -- Allowing separate weights cannot raise the threshold: use the same weight in both coordinates.
  have hc : c ∈ lengths := by
    refine ⟨h.1.1, fun x => ?_⟩
    obtain ⟨s, t, hst, a, ha, hsum⟩ := h.1.2 x
    exact ⟨s, t, hst, fun i => (a i, a i), fun i hi => ⟨ha i hi, ha i hi⟩, hsum⟩
  have hmin := (show lengths.Nonempty from ⟨c, hc⟩).isLeast_natFind
  exact (consecutive_prod_ring_ge A A hM hN hmin).trans (hmin.2 hc)

end MetaMathlibExt
