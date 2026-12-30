/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.ParallelWordAssembly

/-!
# Expected rounds to assemble a genomic word under parallel selection

A target word has `L` letters from an alphabet of `K ≥ 2` letters. In every round each position
that is still incorrect is re-guessed independently and uniformly at random, and a position that
is guessed correctly is kept forever (selection retains every beneficial mutation); the model is
`Domains.Biology.PopulationGenetics.ParallelWordAssembly.guessLaw`, with `rounds` the number of
rounds `T_L` until every letter is correct and `expectedRounds` its mean. Blind search, which
re-guesses the whole word in every round, is `blindRounds`.

Wilf and Ewens state that, as `L → ∞`,

  `E[T_L] = log L / log (K / (K - 1)) + β(L) + O(L⁻¹)`,

where `β` is a periodic function of `log L` (their eq. (7)); that for every `K ≥ 2` the periodic
function stays within `2 × 10⁻⁶` of the constant `1/2 + γ / log (K / (K - 1))`; and that blind
search needs `K ^ L` rounds on average. The statements below follow the source with one
correction: the coefficient of the periodic function. The source's eq. (7), which has the factor
`2πik / log X` in each term, does not give the periodic part of `E[T_L]`: it drops a term of the
source's own eq. (4). The wanted statement uses
`Domains.Biology.PopulationGenetics.ParallelWordAssembly.beta`, whose terms have the factor
`1 + 2πik / log X` (equivalently, the classical series with the terms `-Re (Γ(-2πik / log X)
exp(2πik log_X L))`); see the documentation of that module. The size of the oscillation and the
mean `K ^ L` are asserted in the source without proof.

Source: H. S. Wilf and W. J. Ewens, "There's plenty of time for evolution", Proc. Natl. Acad.
Sci. USA 107 (2010), no. 52, 22454–22456, <https://doi.org/10.1073/pnas.1016207107>, Theorem 1,
eqs. (2)–(7) and the introductory description of the serial model. The locators follow the
numbering of the preprint arXiv:1010.5178. The source derives the expansion from de Bruijn's
asymptotics of Knuth's sum `U_{m,n}` (The Art of Computer Programming, vol. 3, section 5.2.2,
exercise 50), its eq. (4). The source does not prove the expansion with the coefficient used
here, nor its eq. (7); the coefficient `1 + 2πik / log X` is derived from its eq. (4).
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.ParallelWordAssemblyWanted

open MeasureTheory Filter Topology Asymptotics
open Domains.Biology.PopulationGenetics.ParallelWordAssembly

/-- **Expected rounds to assemble a genomic word under parallel selection** (Wilf and Ewens 2010,
Theorem 1, with the coefficient of the periodic function corrected as described in the module
documentation). For an alphabet of `K ≥ 2` letters and for every choice of target words `w L` of
every length `L`:

* every `T_L = rounds (w L)` has finite mean, that is, it is integrable for the law `guessLaw K L`
  of the independent uniform guesses;
* for every `u`, the series of `oscillationTerm (growthBase K) u` converges, so that the periodic
  function `β(L) = beta (growthBase K) L` is given by a convergent series rather than by the `0`
  that `tsum` returns for a divergent series;
* the expected number of rounds satisfies
  `E[T_L] = log L / log (K / (K - 1)) + β(L) + O(L⁻¹)` as `L → ∞`.

Here `log` is the natural logarithm. The function `β` is a periodic function of `log L` of period
`log (K / (K - 1))` (`oscillation_add_one` and `beta_mul_growthBase`). The source's own eq. (7)
for `β`, whose terms carry the factor `2πik / log X` instead of `1 + 2πik / log X`, leaves in
the remainder a periodic part of size about `1.7 × 10⁻⁷` for `K = 2`, so the `O(L⁻¹)` statement
holds for the function used here and not for the printed one. -/
theorem_wanted expectedRounds_asymptotics {K : ℕ} (hK : 2 ≤ K) (w : (L : ℕ) → Fin L → Fin K) :
    (∀ L : ℕ, Integrable (fun g => (rounds (w L) g : ℝ)) (guessLaw K L)) ∧
    (∀ u : ℝ, Summable (oscillationTerm (growthBase K) u)) ∧
    (fun L : ℕ => expectedRounds K L (w L) -
        (Real.log (L : ℝ) / Real.log (growthBase K) + beta (growthBase K) (L : ℝ))) =O[atTop]
      fun L : ℕ => (1 : ℝ) / (L : ℝ)

/-- **The oscillation of `β` is tiny** (Wilf and Ewens 2010, Theorem 1, which asserts it without
proof for their eq. (7)): for every alphabet of `K ≥ 2` letters, `β(L)` deviates from the
constant `1/2 + γ / log (K / (K - 1))` by at most `2 × 10⁻⁶`, whatever `L` is; that is, the
oscillating part satisfies `|oscillation (growthBase K) u| ≤ 2 × 10⁻⁶` for every real
`u = log_X L`. The source does not prove this bound for the function stated here. -/
theorem_wanted abs_oscillation_le {K : ℕ} (hK : 2 ≤ K) (u : ℝ) :
    |oscillation (growthBase K) u| ≤ 2 * (10 : ℝ) ^ (-6 : ℤ)

/-- **Blind search needs `K ^ L` rounds on average** (Wilf and Ewens 2010, Section 2, which
asserts it without proof): for an alphabet of `K ≥ 2` letters, if the whole word is re-guessed
in every round, then every round succeeds independently with probability `K⁻ᴸ`, so the expected
number of rounds `blindExpectedRounds K L w` until the first success is `K ^ L`, for every word
length `L` and target word `w`. -/
theorem_wanted blindExpectedRounds_eq {K : ℕ} (hK : 2 ≤ K) (L : ℕ) (w : Fin L → Fin K) :
    blindExpectedRounds K L w = (K : ℝ) ^ L

end WantedExt.Biology.PopulationGenetics.ParallelWordAssemblyWanted
