/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Monic complex polynomials with a unique root

The multiset of roots counts multiplicities. When it consists of copies of a single root,
its product of linear factors and its sum determine the polynomial and its next coefficient.
-/

namespace Polynomial.Monic

/-- **Recovering the unique root of a monic complex polynomial.** Let $P$ be a monic complex
polynomial of degree $k \ge 1$. If every complex root of $P$ equals $\alpha$, then
$P(w) = (w - \alpha)^k$ and the coefficient of $w^{k-1}$ is $-k\alpha$.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (2026, §6.3, proof of
Proposition 6.3.1, p. 177)][lebl2026scv]. -/
public theorem eq_pow_and_coeff_of_unique_root {P : Polynomial ℂ} {k : ℕ} {α : ℂ}
    (hP : P.Monic) (hk : 1 ≤ k) (hdeg : P.natDegree = k)
    (hroot : ∀ z : ℂ, P.IsRoot z → z = α) :
    P = (X - C α) ^ k ∧ P.coeff (k - 1) = -(k : ℂ) * α := by
  have hs := IsAlgClosed.splits P
  have hroots : P.roots = Multiset.replicate k α :=
    Multiset.eq_replicate.mpr ⟨hs.natDegree_eq_card_roots.symm.trans hdeg,
      fun z hz ↦ hroot z (isRoot_of_mem_roots hz)⟩
  constructor
  · simpa only [hroots, Multiset.map_replicate, Multiset.prod_replicate]
      using hs.eq_prod_roots_of_monic hP
  · simpa only [nextCoeff_of_natDegree_pos (hdeg ▸ hk), hdeg, hroots, Multiset.sum_replicate,
      nsmul_eq_mul, neg_mul] using hs.nextCoeff_eq_neg_sum_roots_of_monic hP

end Polynomial.Monic
