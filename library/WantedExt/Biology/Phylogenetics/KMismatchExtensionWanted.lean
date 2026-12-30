/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.JukesCantor
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Distributions.NegativeBinomialTrials

/-!
# Modes of gap-free extensions with a fixed number of mismatches

The independent comparison model uses one stream of match indicators per candidate start.
The mode bounds concern the two components, not their mixture. The empirical rule on the
ATLAS page substitutes the second peak of a smoothed histogram for the population mode in
the upper bound on the match probability.
-/

namespace WantedExt.Biology.Phylogenetics

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Phylogenetics.JukesCantor (jcDistance)

/-- **Mode of the k-mismatch extension length distribution.** Morgenstern, Schöbel and
Leimeister's claim in the independent comparison model, ignoring end effects. Fix a start `i`
among `L` positions and `k : ℕ`. The measurable match indicators for all candidate starts `j`
and offsets `n ≥ 0` are mutually independent with probabilities `p` at `i` and `q` elsewhere,
where `0 ≤ p < 1` and `0 ≤ q < 1`. Choose a longest initial match from the run lengths, breaking
ties against `i`. A run with no mismatch is assigned length zero on that null event. Skip the
first mismatch. An extension has length `m` when its first `m` comparisons contain exactly `k`
mismatches and the next comparison is a mismatch.

The authors give the homologous selection probability as the sum over `n ≥ 0` of
`(1 - q^n)^(L-1) p^n (1-p)`. For `m ≥ k` they give a mixture with this weight on `H_p` and the
remaining weight on `H_q`, where `H_r(m) = C(m,k) r^(m-k) (1-r)^(k+1)`. The homologous mass
at `m+1` is `(m+1)p/(m+1-k)` times that at `m`, and is no smaller exactly when
`(m+1-k)/(m+1) ≤ p` or both `p = 0` and `m > k` (the zero tail). Each component rises weakly
up to a mode in `[k/(1-r)-1, k/(1-r)]` and falls weakly thereafter. Any homologous mode
`m ≥ k` confines the match probability and
its Jukes–Cantor correction to the curve `r ↦ (r, jcDistance (1-r))` over
`[(m-k)/m, (m+1-k)/(m+1)]`. At `m=k=0` the lower endpoint is `0`. The correction uses the
totalized logarithm and represents a distance only for `r > 1/4` in this interval.

Source: [B. Morgenstern, S. Schöbel and C.-A. Leimeister, *Phylogeny reconstruction based on
the length distribution of k-mismatch common substrings* (Theorem 2 and Eqs. 16–19)
(not read; unverified)][morgenstern2017phylogeny]. -/
public theorem_wanted kMismatch_extension_distribution_mode {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : ℕ} (i : Fin L) (k : ℕ)
    (p q : ℝ) (hp : p ∈ Set.Ico 0 1) (hq : q ∈ Set.Ico 0 1)
    (hit : Fin L × ℕ → Ω → Bool) (hmeas : ∀ a, Measurable (hit a))
    (hindep : iIndepFun hit P)
    (hprob : ∀ j n, P.real {ω | hit (j, n) ω = true} = if j = i then p else q)
    (pick : (Fin L → ℕ) → Fin L) (hmax : ∀ (x : Fin L → ℕ) j, x j ≤ x (pick x))
    (htie : ∀ x, pick x = i → ∀ j, j ≠ i → x j < x i) :
    let run (ω : Ω) (j : Fin L) := sInf {n : ℕ | hit (j, n) ω = false}
    let winner (ω : Ω) := pick (run ω)
    let next (ω : Ω) (n : ℕ) := hit (winner ω, run ω (winner ω) + 1 + n) ω
    let endsAt (m : ℕ) := {ω | ((Finset.range m).filter fun n => next ω n = false).card = k ∧
      next ω m = false}
    let w := P.real {ω | winner ω = i}
    let H (r : ℝ) (m : ℕ) := negBinomialTrialsPMF (k + 1) (1 - r) (m + 1)
    let target (r : ℝ) := (r, jcDistance (1 - r))
    HasSum (fun n : ℕ => (1 - q ^ n) ^ (L - 1) * p ^ n * (1 - p)) w ∧
      (∀ m ≥ k, P.real (endsAt m) = w * H p m + (1 - w) * H q m) ∧
      (∀ m ≥ k, H p (m + 1) = ((m + 1 : ℝ) * p / (m + 1 - k)) * H p m ∧
        (H p m ≤ H p (m + 1) ↔ (m + 1 - k : ℝ) / (m + 1) ≤ p ∨ (p = 0 ∧ k < m))) ∧
      (∀ r ∈ ({p, q} : Set ℝ), ∃ m ≥ k,
        (m : ℝ) ∈ Set.Icc (k / (1 - r) - 1) (k / (1 - r)) ∧
        MonotoneOn (H r) (Set.Icc k m) ∧ AntitoneOn (H r) (Set.Ici m)) ∧
      ∀ m ≥ k, IsMaxOn (H p) (Set.Ici k) m →
        target p ∈ target '' Set.Icc ((m - k : ℝ) / m) ((m + 1 - k : ℝ) / (m + 1))

end WantedExt.Biology.Phylogenetics
