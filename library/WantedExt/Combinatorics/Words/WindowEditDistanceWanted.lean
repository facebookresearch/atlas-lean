/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Edit distances between windows of a random word

For a uniformly random word `X` of length `n` over a finite nonempty alphabet and windows of
length `L = ⌊L̄ ln n⌋₊`, Ganguly, Mossel and Rácz show that with probability tending to `1` the
edit distance between two windows of `X` depends on the shift of their starts in a two-regime
way: it is exactly twice the shift when the shift is at most `c L`, and at least `2 c L`
otherwise.
Random words are counted: the probability of a set of words `X : Fin n → α` is the fraction of
the `Fintype.card (Fin n → α)` words that lie in it. The window of length `L` starting at the
`0`-based position `i` is `(List.ofFn X).extract i (i + L)`, and the edit distance is
`(editDistance x y).ret.distance` of `Cslib.Algorithms.Lean.editDistance`, over an alphabet with
decidable equality.

* `window_editDistance_shift` (Corollary 4.4): there are `c > 0` and `L̄₀` such that for every
  `L̄ ≥ L̄₀` the dichotomy holds for all pairs of starts with probability tending to `1`.

The upper bound, distance at most `2 * Nat.dist i j` between windows of length at most `m` starting
at `i` and `j`, holds for every word: it is `Cslib.Algorithms.Lean.editDistance_extract_le`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.1 (Corollary 4.4, from Lemmas 4.2 and 4.3, proved in
Appendix A).
-/

@[expose] public section

namespace WantedExt.Combinatorics.Words.WindowEditDistanceWanted

open Cslib.Algorithms.Lean Filter Topology

/-- **Shift lemma for windows of a random word** (Ganguly, Mossel and Rácz, Corollary 4.4). Let
`α` be a finite nonempty alphabet with decidable equality, and for `L̄ : ℝ` and `n : ℕ` let
`L = ⌊L̄ ln n⌋₊`. There are `c > 0` and `L̄₀` such that for every `L̄ ≥ L̄₀` the fraction of the
words `X : Fin n → α` with the following property tends to `1` as `n → ∞`: for all `0`-based
starts `i, j ≤ n - L` of windows `(List.ofFn X).extract i (i + L)` of length `L` of `X`, (a) if
`|i - j| ≤ c L`, the two windows are at edit distance exactly `2 |i - j|`, and (b) if
`|i - j| > c L`, they are at edit distance at least `2 c L`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.1, Corollary 4.4. -/
public theorem_wanted window_editDistance_shift {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] :
    ∃ c : ℝ, 0 < c ∧ ∃ Lbar₀ : ℝ, ∀ Lbar : ℝ, Lbar₀ ≤ Lbar →
      Tendsto (fun n : ℕ =>
        let L := ⌊Lbar * Real.log n⌋₊
        (Nat.card {X : Fin n → α | ∀ i j : ℕ, i ≤ n - L → j ≤ n - L →
          ((Nat.dist i j : ℝ) ≤ c * L →
            (editDistance ((List.ofFn X).extract i (i + L))
              ((List.ofFn X).extract j (j + L))).ret.distance = 2 * Nat.dist i j) ∧
          (c * L < Nat.dist i j →
            2 * c * L ≤ ((editDistance ((List.ofFn X).extract i (i + L))
              ((List.ofFn X).extract j (j + L))).ret.distance : ℝ))} : ℝ) /
          Fintype.card (Fin n → α)) atTop (𝓝 1)

end WantedExt.Combinatorics.Words.WindowEditDistanceWanted
