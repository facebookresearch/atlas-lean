/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Combinatorics.InfiniteWord.GutkovskiyFloor
public import MathlibExt.Combinatorics.InfiniteWord.GutkovskiyModTwo
public import MathlibExt.Combinatorics.InfiniteWord.IrvineConjecture
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.Combinatorics.Words.KimberlingRightSpecialFactors
public import WantedExt.Combinatorics.Words.MetaAutomaticSequencesWanted

/-! # Irvine's conjecture on Gutkovskiy's sequence (Shallit)

Statements from Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*,
INTEGERS 24 (2024), Article A51. Letters `0, 1` of Kimberling's word are `false, true`, and
the word `k = k₁k₂⋯` is indexed from `0` (`kimberlingWord i = k_{i+1}`, the paper's `k'_i`);
the paper's convention `k₀ = 0` only shifts indices. The numbers `K_n = |K_n|` are the lengths
`(kimberlingBlock n).length`.
-/

namespace MetaMathlibExt

open Filter

@[expose] public section

/-- **The first Kimberling block.** For Kimberling's morphism $h$ on $\{0, 1\}$, given by
$h(1) = 110$ and $h(0) = 11$, the block $K_1 = h(1)$ is the word $110$.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Section 2. -/
public theorem kimberlingBlock_one : kimberlingBlock 1 = [true, true, false] := rfl

/-- **The second Kimberling block.** For Kimberling's morphism $h$ on $\{0, 1\}$, given by
$h(1) = 110$ and $h(0) = 11$, the block $K_2 = h^2(1)$ is the word $11011011$.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Section 2. -/
public theorem kimberlingBlock_two :
    kimberlingBlock 2 = [true, true, false, true, true, false, true, true] := rfl

/-- **The first letters of Kimberling's word.** The first four letters of Kimberling's word
$k = k_1 k_2 k_3 \cdots$ are $k_1 k_2 k_3 k_4 = 1101$.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Table 1. -/
public theorem kimberlingWord_initial :
    kimberlingWord 0 = true ∧ kimberlingWord 1 = true ∧ kimberlingWord 2 = false ∧
      kimberlingWord 3 = true := by
  decide

/-- **The 101st letter of Kimberling's word.** The letter $k_{101}$ of Kimberling's word
$k = k_1 k_2 k_3 \cdots$ is $0$ (OEIS A285431).

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Section 2. -/
public theorem kimberlingWord_hundred : kimberlingWord 100 = false := by
  decide

/-- **Factor complexity of Kimberling's word.** Let $\rho(n)$ be the factor complexity of
Kimberling's word $k$, the number of distinct factors of $k$ of length $n$. Then, as $n \to \infty$
over the natural numbers, $\limsup \rho(n)/n = (30 + \sqrt{3})/23$ and
$\liminf \rho(n)/n = (3 + \sqrt{3})/4$.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Corollary 1 (`integers-2024-A51-cor-1`). -/
public theorem_wanted limsup_liminf_wordFactorComplexity_kimberlingWord :
    limsup (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop =
        (30 + √3) / 23 ∧
      liminf (fun n : ℕ ↦ (wordFactorComplexity kimberlingWord n : ℝ) / n) atTop =
        (3 + √3) / 4

end

end MetaMathlibExt
