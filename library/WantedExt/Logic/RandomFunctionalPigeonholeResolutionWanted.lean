/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.RandomFunctionalPigeonholeResolution

@[expose] public section

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Filter

/-- For a natural number `k` and real `ε`, the left degree is `⌈(16k/ε)²⌉`, with value zero when
`ε = 0`. -/
noncomputable def leftDegree (k : ℕ) (ε : ℝ) : ℕ :=
  ⌈((16 * (k : ℝ)) / ε) ^ (2 : ℕ)⌉₊

/-- For each integer `k ≥ 2` and real `ε > 0`, with `m = n^k` pigeons and left degree
`⌈(16k/ε)^2⌉`, the probability that every resolution refutation of the functional
pigeonhole CNF has at least `exp(c * n^(1-ε))` clause lines tends to one, for some real
`c > 0` independent of `n`. There are no clauses requiring a hole to be selected.
The sample space is nonempty and `m > n` for all sufficiently large `n`.

Source: S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov,
*Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching
Formulas over Sparse Graphs*, CCC 2020, Corollary 17 and the degree condition of
Corollary 15, §4.1, p. 28:14; clauses (1a)–(1c), p. 28:2; distribution and refutation
length in §2. https://doi.org/10.4230/LIPIcs.CCC.2020.28 -/
public theorem_wanted resolution_length_lower_bound (k : ℕ) (hk : 2 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ =>
        longRefutationProbability (n ^ k) n (leftDegree k ε)
          (Real.exp (c * (n : ℝ) ^ (1 - ε)))) atTop (nhds 1)

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted
