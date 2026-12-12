/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend
public import Domains.Biology.ComputationalBiology.SeedChainExtend

/-!
# Expected runtime and recoverability of k-mer seed-chain-extend, without and with sketching

Shaw and Yu's main theorem for `k`-mer seed-chain-extend on random strings, in the model of
`Domains.Biology.ComputationalBiology.SeedChainExtend`: a uniformly random DNA string `S` of
`n + k - 1` letters and a copy `S′` of `m + k - 1` of its letters, from position `p`, with
independent point substitutions at rate `θ`. With `0 < θ < 0.206`, `α = -log₄ (1 - θ)`,
`C > 2 / (1 - 2 α)`, `m = Ω(n^{2 C α + ε})`, `m < n`, `k = ⌈C log₄ n⌉` and gap parameter
`ζ = 1 / (6 g(n))`, every optimal chain has expected extension cost `O(m n^{C α} log n)` and
expected recoverability `1 - O(1 / √m)`, and the expected chaining cost `N log N` is
`O(m n^{-C α} log m)`.

The source takes `k = C log₄ n`; the statement uses its integer ceiling, which changes
`4^k` and `(1 - θ)^k` by at most constant factors. The cost models are those of the source:
extension fills the rectangles between consecutive chained anchors in quadratic time, sorting
and optimal linear-gap chaining take `O(N log N)` time for `N` anchors, and the longer string
`S` is already seeded.

With open syncmer sketching (`Domains.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend`),
anchors are formed only from selected `k`-mers. The number `k - s + 1` of `s`-mers in a `k`-mer is
odd, and the order on the `s`-mers is uniformly random, independent of the strings and of the
mutations. Shaw and Yu's Theorem 2 then states the expected extension cost
`O(min(c⁻² m n^{C α} log³ n, c m n^{C α} log n))`, the expected chaining cost
`O(c⁻¹ m n^{-C α} log m)` and the expected recoverability `1 - O(1 / √m)`, where `1/c` is the
expected fraction of selected `k`-mers, `c = O(log n) < k`, and the gap parameter is
`ζ = 1 / (6 g′(n))`.

## References

* J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
  time through an average-case analysis of the seed-chain-extend heuristic", Genome Research
  33(7) (2023), doi:10.1101/gr.277637.122: Results ("Theoretical results"), Theorem 1, and
  Methods ("Proof of nonsketched main result"); Theorem 2 and Methods ("Sketching and local
  k-mer selection") for the sketched statement.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SeedChainExtendWanted

open Filter MeasureTheory
open Domains.Biology.ComputationalBiology.SeedChainExtend
open Domains.Biology.ComputationalBiology.OpenSyncmerSeedChainExtend
open scoped BigOperators

/-- **Expected runtime and recoverability of k-mer seed-chain-extend.** Let `0 < θ < 0.206`,
`α = mutationExponent θ = -log₄ (1 - θ)`, `C > 2 / (1 - 2 α)` and `ε > 0`, and let `m n` and
`p n` satisfy, for some `c > 0`, eventually `m n ≥ c n^{2 C α + ε}` and `m n < n`, and always
`p n + m n ≤ n`. Under `law 4 θ n (m n) k (p n)` with `k = seedLength C n = ⌈C log₄ n⌉`, there
is `K` such that, for all large `n` and every map `opt` that chooses for each pair of strings an
optimal chain for the gap parameter `ζ = gapParameter C θ n = 1 / (6 g(n))`:

* the expected extension cost `∑ G_ℓ G′_ℓ` of `opt` is at most `K m n^{C α} log n`;
* the expected chaining cost `N log N` is at most `K m n^{-C α} log m`;
* the expected recoverability of `opt` is at least `1 - K / √m`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost
O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome
Research 33(7) (2023), Results, "Theoretical results", Theorem 1. -/
theorem_wanted expected_runtime_recoverability {θ C ε : ℝ} (hθ₀ : 0 < θ) (hθ : θ < 0.206)
    (hC : 2 / (1 - 2 * mutationExponent θ) < C) (hε : 0 < ε) (m p : ℕ → ℕ)
    (hm : ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 * C * mutationExponent θ + ε) ≤ m n)
    (hmn : ∀ᶠ n : ℕ in atTop, m n < n) (hp : ∀ n, p n + m n ≤ n) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ opt : Sample 4 n (m n) (seedLength C n) → List (ℕ × ℕ),
      (∀ ω, IsOptimalChain (seedLength C n) (List.ofFn ω.1) (List.ofFn ω.2)
        (gapParameter C θ n) (opt ω)) →
      ∫ ω, (extensionCost (seedLength C n) (opt ω) : ℝ)
          ∂law 4 θ n (m n) (seedLength C n) (p n) ≤
        K * m n * (n : ℝ) ^ (C * mutationExponent θ) * Real.log n ∧
      ∫ ω, chainingCost (numAnchors (seedLength C n) (List.ofFn ω.1) (List.ofFn ω.2))
          ∂law 4 θ n (m n) (seedLength C n) (p n) ≤
        K * m n * (n : ℝ) ^ (-(C * mutationExponent θ)) * Real.log (m n) ∧
      1 - K / Real.sqrt (m n) ≤
        ∫ ω, recoverability (seedLength C n) (p n) (m n + seedLength C n - 1) (opt ω)
          ∂law 4 θ n (m n) (seedLength C n) (p n)

/-- **Bounds for expected chaining, extension and recoverability with open syncmers.** Under the
hypotheses of `expected_runtime_recoverability` (`0 < θ < 0.206`,
`α = mutationExponent θ = -log₄ (1 - θ)`, `C > 2 / (1 - 2 α)`, `ε > 0`, eventually
`m n ≥ a n^{2 C α + ε}` for some `a > 0` and `m n < n`, always `p n + m n ≤ n`, and
`k = seedLength C n = ⌈C log₄ n⌉`), sketch the seeds by the open syncmer rule (`IsOpenSyncmer`) with
`s = s n`, where eventually `s < k` and `w = k - s + 1` is odd, under the ranks `smerRank 4 s π` of
a uniformly random permutation `π` independent of the strings and of the mutations. Let
`ρ = openSyncmerDensity 4 s k` be the expected fraction of selected `k`-mers, which the source
writes `1/c`, and assume `c < k` and `c = O(log n)`, written `1 < ρ k` eventually and, for some
`c₀`, `1 ≤ c₀ ρ ln n` eventually (both forms force `ρ > 0`). The second follows from the first, as
`k ≤ C log₄ n + 1` and `C > 0`; it is kept, as `_hclog`, because the source states it. Then there is
`K` such that, for all large `n` and every map `opt` that chooses, for each pair of strings and each
`π`, an optimal chain of sketched anchors (`IsOptimalSketchedChain`) for the gap parameter
`ζ = sketchedGapParameter C θ n = 1 / (6 g′(n))`, with expectations over the strings
(`law 4 θ n (m n) k (p n)`) and over `π`:

* the expected extension cost `∑ G_ℓ G′_ℓ` of `opt` is at most
  `K min(ρ² m n^{C α} (ln n)³, ρ⁻¹ m n^{C α} ln n)`;
* the expected chaining cost `N* log N*` of the `N*` sketched anchors is at most
  `K ρ m n^{-C α} ln m`;
* the expected recoverability of `opt` is at least `1 - K / √m`.

These are upper bounds, not a comparison of the costs themselves. The bound for extension is that of
`expected_runtime_recoverability` times `min(ρ² (ln n)², ρ⁻¹)`, a factor that need not stay bounded:
it is of order `(ln n)^{2/3}` when `ρ⁻¹` is.

Logarithms are natural; the source's base-`4` logarithms change only `K`. The source takes
`k = C log₄ n`; the statement uses its integer ceiling. The source approximates `ρ` by
`1/(k - s + 1)`, neglecting an error term; the statement uses `ρ` itself.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost
O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome
Research 33(7) (2023), Results, "Theoretical results", Theorem 2, where `1/c` is the expected
fraction of selected `k`-mers, as defined just before it; Methods, "Sketching and local k-mer
selection", for the open syncmer rule and its standing assumption that `k - s + 1` is odd. -/
theorem_wanted open_syncmer_sketched_runtime_recoverability {θ C ε : ℝ} (hθ₀ : 0 < θ)
    (hθ : θ < 0.206) (hC : 2 / (1 - 2 * mutationExponent θ) < C) (hε : 0 < ε) (m p s : ℕ → ℕ)
    (hm : ∃ a > 0, ∀ᶠ n : ℕ in atTop, a * (n : ℝ) ^ (2 * C * mutationExponent θ + ε) ≤ m n)
    (hmn : ∀ᶠ n : ℕ in atTop, m n < n) (hp : ∀ n, p n + m n ≤ n)
    (hs : ∀ᶠ n : ℕ in atTop, s n < seedLength C n ∧ Odd (seedLength C n + 1 - s n))
    (hck : ∀ᶠ n : ℕ in atTop,
      1 < openSyncmerDensity 4 (s n) (seedLength C n) * seedLength C n)
    (_hclog : ∃ c₀ : ℝ, ∀ᶠ n : ℕ in atTop,
      1 ≤ c₀ * openSyncmerDensity 4 (s n) (seedLength C n) * Real.log n) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ opt : Sample 4 n (m n) (seedLength C n) →
          Equiv.Perm (Fin (Fintype.card (Fin (s n) → Fin 4))) → List (ℕ × ℕ),
        (∀ ω π, IsOptimalSketchedChain (seedLength C n) (s n) (smerRank 4 (s n) π)
          (List.ofFn ω.1) (List.ofFn ω.2) (sketchedGapParameter C θ n) (opt ω π)) →
        (𝔼 π, ∫ ω, (extensionCost (seedLength C n) (opt ω π) : ℝ)
            ∂law 4 θ n (m n) (seedLength C n) (p n)) ≤
          K * min (openSyncmerDensity 4 (s n) (seedLength C n) ^ 2 * m n *
              (n : ℝ) ^ (C * mutationExponent θ) * Real.log n ^ 3)
            ((openSyncmerDensity 4 (s n) (seedLength C n))⁻¹ * m n *
              (n : ℝ) ^ (C * mutationExponent θ) * Real.log n) ∧
        (𝔼 π, ∫ ω, chainingCost (numSketchedAnchors (seedLength C n) (s n) (smerRank 4 (s n) π)
            (List.ofFn ω.1) (List.ofFn ω.2)) ∂law 4 θ n (m n) (seedLength C n) (p n)) ≤
          K * openSyncmerDensity 4 (s n) (seedLength C n) * m n *
            (n : ℝ) ^ (-(C * mutationExponent θ)) * Real.log (m n) ∧
        1 - K / Real.sqrt (m n) ≤
          𝔼 π, ∫ ω, recoverability (seedLength C n) (p n) (m n + seedLength C n - 1) (opt ω π)
            ∂law 4 θ n (m n) (seedLength C n) (p n)

end WantedExt.Biology.ComputationalBiology.SeedChainExtendWanted
