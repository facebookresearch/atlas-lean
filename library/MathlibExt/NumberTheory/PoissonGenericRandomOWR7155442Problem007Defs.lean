/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted

open Filter Topology

/-- The number of occurrences of the word `w` of length `n` in the binary sequence `x` starting at
one of the first `N` positions: the `i < N` with `x (i + j) = w j` for every `j < n` (occurrences
inside `x 0, …, x (N + n - 2)`, as in Álvarez-Becher-Mereb, Definition 1). -/
def occurrences (x : ℕ → Bool) (N n : ℕ) (w : Fin n → Bool) : ℕ :=
  ((Finset.range N).filter fun i => ∀ j : Fin n, x (i + j) = w j).card

/-- Rudnick's Poisson genericity (Oberwolfach Report 21/2021, p. 1178; Álvarez-Becher-Mereb,
Definition 1, base `2`): for every real `λ > 0` and every `k ≥ 0`, the proportion of the `2^n`
binary words of length `n` that occur exactly `k` times at the first `⌊λ 2^n⌋` starting positions of
`x` tends to `e^{-λ} λ^k / k!` as `n → ∞`. -/
def IsPoissonGeneric (x : ℕ → Bool) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ k : ℕ,
    Tendsto (fun n : ℕ =>
        ((Finset.univ.filter fun w : Fin n → Bool =>
            occurrences x ⌊lam * 2 ^ n⌋₊ n w = k).card : ℝ) / 2 ^ n)
      atTop (𝓝 (Real.exp (-lam) * lam ^ k / k.factorial))

/-- Becher's question (1) (Oberwolfach Report 21/2021, p. 1179): there is a computable Poisson
generic binary sequence. -/
def computablePoissonGenericExists : Prop :=
  ∃ x : ℕ → Bool, Computable x ∧ IsPoissonGeneric x

end MathlibExt.NumberTheory.PoissonGenericRandomOWR7155442Problem007Wanted
