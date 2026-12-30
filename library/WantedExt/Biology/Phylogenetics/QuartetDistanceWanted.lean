/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.CherryDistribution
public import Domains.Biology.Phylogenetics.QuartetDistance
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Expected quartet distance of random completions

The `k` pinned and `m` free taxa label an unrooted binary tree of order `n = k + m`.
The reference labelling of the free leaves is arbitrary. The two draws in `expectedDistance`
are independent, not conditioned to differ.

For fixed rational `α` in `[0,1]`, write `α = r / (r + s)` with natural `r,s` not both zero.
Putting `k = r d` and `m = s d` and letting `d` grow covers every admissible order when the
fraction is reduced. The endpoint cases have `r = 0` or `s = 0`.

## References

* [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
  (numbering throughout: arXiv:2111.13101v1, §§2–4)][snir2022quartet]
-/

namespace Domains.Biology.Phylogenetics.QuartetDistance

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted (cherryCount)
open Asymptotics Filter
open scoped BigOperators

open Classical in
/-- For any four-set `q` and any of its three resolutions `ρ`, a uniform completion misses
`ρ` with probability `2/3` if at most one taxon is pinned. If all four are pinned, every
completion displays the resolution of the reference tree.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§3.1, pp. 7–8, types 0, 1 and 4)][snir2022quartet]. -/
public theorem_wanted completion_quartet_cases {k m : ℕ} (T : UnrootedBinaryTree (Fin k ⊕ Fin m)) :
    ∀ q ∈ quartets, ∀ ρ ∈ resolutions q,
      (q.toLeft.card ≤ 1 →
        (𝔼 σ : Equiv.Perm (Fin m), if Induces (completion T σ) q ρ then (0 : ℝ) else 1) = 2 / 3) ∧
      (q.toLeft.card = 4 → Induces T q ρ → ∀ σ, Induces (completion T σ) q ρ)

/-- With no pins, two independent uniform labellings of any fixed tree of order `n` disagree
on two thirds of its four-sets in expectation.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§2, pp. 4–5)][snir2022quartet]. -/
public theorem_wanted expectedDistance_no_pins {n : ℕ} (T : UnrootedBinaryTree (Fin 0 ⊕ Fin n)) :
    expectedDistance T = 2 / 3 * (n.choose 4 : ℝ)

/-- For three distinct pinned taxa and at least one free leaf, the three possible choices of
which pinned pair stays together have probabilities summing to one.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§3.1, p. 8, type 3)][snir2022quartet]. -/
public theorem_wanted tripleProb_sum {k m : ℕ} (T : UnrootedBinaryTree (Fin k ⊕ Fin m))
    (a b c : Fin k) :
    0 < m → a ≠ b → a ≠ c → b ≠ c →
      tripleProb T a b c + tripleProb T a c b + tripleProb T b c a = 1

/-- **Exact expected quartet distance.** With `k` pins and `m` free leaves, start with
`2/3` times the number of four-sets containing at most one pin. For each pinned pair add
`choose(m,2) (2p - 3p²/2)`, where `p` is its separation probability. For each pinned triple
add `2m (xy + xz + yz)`, where `x,y,z` are the three probabilities of pairing two of the pins
against the third and a uniform free leaf. Increasing indices count each pair or triple once.
Empty free samples give zero averages and zero weights, including when all taxa are pinned.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§2, p. 5 and §3.1, equation (1), pp. 8–9)][snir2022quartet]. -/
public theorem_wanted expectedDistance_eq {k m : ℕ} (T : UnrootedBinaryTree (Fin k ⊕ Fin m)) :
    expectedDistance T =
      2 / 3 * (m.choose 4 : ℝ) + 2 / 3 * (k : ℝ) * (m.choose 3 : ℝ) +
      (m.choose 2 : ℝ) * (∑ a : Fin k, ∑ b ∈ Finset.Ioi a,
        (2 * separationProb T a b - 3 / 2 * separationProb T a b ^ 2)) +
      2 * (m : ℝ) * (∑ a : Fin k, ∑ b ∈ Finset.Ioi a, ∑ c ∈ Finset.Ioi b,
        (tripleProb T a b c * tripleProb T a c b + tripleProb T a b c * tripleProb T b c a +
          tripleProb T a c b * tripleProb T b c a))

/-- **Minimum over shapes and pin placements.** With `k` pins and `m` free leaves, both
positive, the minimum is `2/3 (choose(m,4) + k choose(m,3))`. Some tree has the pinned set
as one side of an edge; at order at least four it can be a caterpillar (exactly two pairs
of leaves sharing a neighbour). Every such edge realizes the minimum: pinned pairs are never
separated and each triple probability is zero or one. An endpoint is a leaf exactly when
its side has size one. The source uses internal edges; the singleton sides here use pendant
edges instead.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§2, pp. 4, 6 and §3.2, pp. 9–10)][snir2022quartet]. -/
public theorem_wanted minExp_eq_and_attainment (k m : ℕ) :
    0 < k → 0 < m →
    let S : Finset (Fin k ⊕ Fin m) := Finset.univ.map Function.Embedding.inl
    minExp k m = 2 / 3 * (m.choose 4 : ℝ) + 2 / 3 * (k : ℝ) * (m.choose 3 : ℝ) ∧
    (∃ T : UnrootedBinaryTree (Fin k ⊕ Fin m), S ∈ edgeSplits T ∧ (4 ≤ k + m → cherryCount T = 2)) ∧
    ∀ (T : UnrootedBinaryTree (Fin k ⊕ Fin m)) (p v : T.V), T.G.Adj p v → edgeSide T p v = S →
      expectedDistance T = minExp k m ∧ (T.G.degree v = 1 ↔ k = 1) ∧ (T.G.degree p = 1 ↔ m = 1) ∧
      (∀ a b, a ≠ b → separationProb T a b = 0) ∧
      ∀ a b c, a ≠ b → a ≠ c → b ≠ c → tripleProb T a b c = 0 ∨ tripleProb T a b c = 1

/-- **Asymptotic minimum.** Fix a rational pinned fraction `α = r/(r+s)` between zero and one
inclusive. Along orders `n = (r+s)d` the minimum is asymptotic to
`(2/3 (1-α)^4 + 8/3 α (1-α)^3)` times the number of four-sets. At `α = 1` equivalence to zero
means eventual equality to zero.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(§2, pp. 5–6, Theorem 2.2 and §3.2)][snir2022quartet]. -/
public theorem_wanted minExp_asymptotic (r s : ℕ) :
    0 < r + s →
    let α : ℝ := (r : ℝ) / (r + s : ℕ)
    (fun d : ℕ => minExp (r * d) (s * d)) ~[atTop] fun d : ℕ =>
      (2 / 3 * (1 - α) ^ 4 + 8 / 3 * α * (1 - α) ^ 3) * (((r + s) * d).choose 4 : ℝ)

/-- **Asymptotic maximum of the expectation.** Fix `α = r/(r+s)` in `[0,1]`, with `r,s`
natural and not both zero. For `n = (r+s)d` the maximum lies between `L` and `U` times the
number of four-sets, up to additive errors of order `o(n^4)`. The coefficients are
`L = 2/3 - (10α^4 + 32α^3 + 12α^2)/81` and `U = 2/3 - (653α^4 + 414α^3 + 33α^2)/1650`.
For `0 < α < 1`, `U` is strictly below the separate-penalty bound `2/3 - 2α^4/3`.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(Theorem 2.3, p. 6 and §4, pp. 10–15)][snir2022quartet]. -/
public theorem_wanted maxExp_asymptotic_bounds (r s : ℕ) :
    0 < r + s →
    let α : ℝ := (r : ℝ) / (r + s : ℕ)
    let L := 2 / 3 - (10 * α ^ 4 + 32 * α ^ 3 + 12 * α ^ 2) / 81
    let U := 2 / 3 - (653 * α ^ 4 + 414 * α ^ 3 + 33 * α ^ 2) / 1650
    let n := fun d : ℕ => (r + s) * d
    (0 < r → 0 < s → U < 2 / 3 - 2 / 3 * α ^ 4) ∧
    ∃ l u : ℕ → ℝ, l =o[atTop] (fun d => (n d : ℝ) ^ 4) ∧ u =o[atTop] (fun d => (n d : ℝ) ^ 4) ∧
      ∀ᶠ d in atTop, L * ((n d).choose 4 : ℝ) + l d ≤ maxExp (r * d) (s * d) ∧
        maxExp (r * d) (s * d) ≤ U * ((n d).choose 4 : ℝ) + u d

/-- **Half the taxa pinned.** As `d` grows with `d` pinned and `d` free leaves, the minimum
is asymptotic to `5/24` times the number of four-sets. The maximum as a fraction of that count
lies eventually between `0.572 - ε` and `0.606 + ε` for each positive `ε`.

Source: [S. Snir, O. Weissberg and R. Yuster, *On the quartet distance given partial information*
(Theorems 2.2 and 2.3, p. 6)][snir2022quartet]. -/
public theorem_wanted extrema_half_pinned :
    ((fun d : ℕ => minExp d d) ~[atTop] fun d : ℕ => 5 / 24 * ((2 * d).choose 4 : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop,
      (0.572 - ε) * ((2 * d).choose 4 : ℝ) ≤ maxExp d d ∧
      maxExp d d ≤ (0.606 + ε) * ((2 * d).choose 4 : ℝ)

end Domains.Biology.Phylogenetics.QuartetDistance
