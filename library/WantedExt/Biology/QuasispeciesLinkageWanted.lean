/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

/-!
# Linkage bound for a non-viable double mutant under the quasispecies model

Expected counts of the four 2-haplotypes at two biallelic loci follow a mutation–selection
recursion. When mutation is rarer than no change, a non-viable double mutant cannot show positive
linkage disequilibrium, the fact behind the linkage test of Mohebbi et al. (2024) for coordinated
substitution networks of viral variants.
-/

@[expose] public section

namespace WantedExt.Biology.QuasispeciesLinkageWanted

/-- **Linkage bound for a non-viable double mutant under the quasispecies model.** Fix two loci
`u` and `v`, each with a reference allele `0` and an alternative allele `1`. Let `E t i j` be the
expected count of the 2-haplotype `(i, j)` at time `t`, let `f i j ≥ 0` be its fitness, and let
`qu k i` (respectively `qv l j`) be the probability that allele `k` mutates to allele `i` at locus
`u` (respectively `l` to `j` at locus `v`). The expected counts follow the quasispecies recursion

`E (t + 1) i j = ∑_{k, l ∈ {0, 1}} f k l · qu k i · qv l j · E t k l`

from nonnegative initial counts `E 0 i j ≥ 0`, and mutation is rarer than no change:
`0 < qu i j < qu i i` and `0 < qv i j < qv i i` for `i ≠ j`. No other property of the mutation
probabilities is assumed. If the double mutant is non-viable, `f 1 1 = 0`, then at every time
`t ≥ 1`

`E t 1 1 ≤ E t 0 1 · E t 1 0 / E t 0 0`.

When `E t 0 0 = 0` the right side is `0`, by the convention for division by zero.

Source: F. Mohebbi, A. Zelikovsky, S. Mangul, G. Chowell and P. Skums, *Early detection of
emerging viral variants through analysis of community structure of coordinated substitution
networks*, Nature Communications 15 (2024), article 2838, Methods, "Inference of coordinated
substitution networks", Eqs. (4)–(6) and Theorem 1, doi:10.1038/s41467-024-47304-6. -/
theorem_wanted doubleMutant_le_of_nonviable {f qu qv : Fin 2 → Fin 2 → ℝ}
    {E : ℕ → Fin 2 → Fin 2 → ℝ} (hf : ∀ i j, 0 ≤ f i j) (hE₀ : ∀ i j, 0 ≤ E 0 i j)
    (hqu : ∀ i j, i ≠ j → 0 < qu i j ∧ qu i j < qu i i)
    (hqv : ∀ i j, i ≠ j → 0 < qv i j ∧ qv i j < qv i i)
    (hE : ∀ t i j, E (t + 1) i j = ∑ k, ∑ l, f k l * qu k i * qv l j * E t k l)
    (hf₁₁ : f 1 1 = 0) {t : ℕ} (ht : 1 ≤ t) :
    E t 1 1 ≤ E t 0 1 * E t 1 0 / E t 0 0

end WantedExt.Biology.QuasispeciesLinkageWanted
