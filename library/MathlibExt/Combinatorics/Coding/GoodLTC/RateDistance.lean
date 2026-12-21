/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance.Distance
public import MathlibExt.Combinatorics.Coding.GoodLTC.RateDistance.Rate

import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Rate and distance of the left-right Cayley expander code

This file proves `squareCode_rate_distance`, the rate and distance of the left-right Cayley expander
code of Dinur, Evra, Livne, Lubotzky and Mozes: for `0 ≤ λ < δ₁`, with `δ₂ = δ₁² (δ₁ - λ)`, for
every finite group `G` with a labelled symmetric generating family of size `r` whose Cayley graph
is a `λ`-expander and every code `C ⊆ 𝔽₂^r` with relative distance at least `δ₁`,

* `|G| r² ≤ 4 · #squares`, in fact with equality (`SymmGen.card_mul_sq_eq_four_mul_card_square`);
* every nonzero codeword of the square code has weight at least `δ₂ · #squares`
  (`SymmGen.IsExpander.le_hammingNorm_of_mem_squareCode`);
* `dim(square code) ≥ (4 dim C / r - 3) · #squares` (`SymmGen.rate_le_finrank_squareCode`).

No no-conjugacy condition is assumed: the four corners of a square need not be distinct, and a
square may occur several times in the local view of a vertex.

## References

* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Remarks 2.2–2.3, Lemma 3.3 and Proposition 3.5.
-/

namespace MathlibExt.Combinatorics.GoodLTC

/-- **Rate and distance of the left-right Cayley expander code.** Let $0 \le \lambda < \delta_1$.
There is $\delta_2 > 0$ with the following property. Let $G$ be a finite group, a labelled symmetric
generating family $(g_i)_{i < r}$ of $G$ that is a $\lambda$-expander, and
$C \subseteq \mathbb{F}_2^r$ a linear code whose nonzero codewords all have weight at least
$\delta_1 r$. Let $N$ be the number of squares of the left-right Cayley complex and $C'$ the
left-right Cayley expander code of $C$. Then $|G|\, r^2 \le 4N$, every nonzero codeword of $C'$ has
weight at least $\delta_2 N$, and $\dim C' \ge (4 \dim C / r - 3)\, N$.

Source: after Proposition 3.5 of I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good
locally testable codes*, arXiv:2207.11929v1, with the same family on both sides. -/
theorem squareCode_rate_distance :
    ∀ δ₁ lam : ℝ, 0 ≤ lam → lam < δ₁ → ∃ δ₂ : ℝ, 0 < δ₂ ∧
      ∀ (G : Type) [Group G] [Fintype G] (r : ℕ) (S : SymmGen G r), S.IsExpander lam →
      ∀ C : Submodule (ZMod 2) (Fin r → ZMod 2), RelDistAtLeast C δ₁ →
        (Fintype.card G : ℝ) * r ^ 2 ≤ 4 * Fintype.card S.Square ∧
        (∀ f ∈ S.squareCode C, f ≠ 0 → δ₂ * Fintype.card S.Square ≤ hammingNorm f) ∧
        (4 * (Module.finrank (ZMod 2) C : ℝ) / r - 3) * Fintype.card S.Square ≤
          Module.finrank (ZMod 2) (S.squareCode C) := by
  intro δ₁ lam hlam hlt
  have hδ₁ : 0 < δ₁ := hlam.trans_lt hlt
  have hd : 0 < δ₁ - lam := by linarith
  refine ⟨δ₁ ^ 2 * (δ₁ - lam), by positivity, ?_⟩
  intro G _ _ r S hS C hC
  refine ⟨by exact_mod_cast S.card_mul_sq_eq_four_mul_card_square.le, ?_,
    S.rate_le_finrank_squareCode C⟩
  intro f hf hf0
  exact hS.le_hammingNorm_of_mem_squareCode hlam hδ₁.le hC hf hf0

end MathlibExt.Combinatorics.GoodLTC

end
