/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing
public import CSLibExt.Logic.RandomFunctionalPigeonholeResolutionResolutionLengthLowerBound

@[expose] public section

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Cslib.Logic.LegacyPL Filter
open scoped Asymptotics

/-- For every integer sequence `m(n) > n` with `log m(n) = o((log n)^2)`, independently
sample at each pigeon a uniform subset of exactly `⌈log₂ m(n)⌉` distinct holes; this degree is
at most `n` for all large `n`, and `longRefutationProbability` assigns zero to the finitely many
remaining `n`.

Asymptotically almost surely, the minimum general resolution-refutation length of the
functional pigeonhole CNF is at least `exp(Ω(n^(1-o(1))))`: there are a constant `c > 0` and a
nonnegative sequence `ε(n) → 0` for which the probability that every refutation has at least
`exp(c * n^(1-ε(n)))` clause lines tends to one. In particular, for every fixed real `η > 0`,
the probability that every refutation has at least `exp(n^(1-η))` clause lines tends to one.
Probability concerns the graph, and length counts all clause lines.

Source: S. F. de Rezende, J. Nordström, K. Risse, and D. Sokolov,
*Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching
Formulas over Sparse Graphs*, CCC 2020, https://doi.org/10.4230/LIPIcs.CCC.2020.28,
Corollary 16, §4.1, p. 28:14; clauses (1a)–(1c), p. 28:2; §2 for sampling and length. -/
public theorem_wanted randomFunctionalPigeonholeResolutionLength
    (m : ℕ → ℕ) (hm : ∀ n, n < m n)
    (hgrowth : (fun n : ℕ => Real.log (m n : ℝ)) =o[atTop]
      (fun n : ℕ => (Real.log (n : ℝ)) ^ 2)) :
    (∀ᶠ n in atTop, Nat.clog 2 (m n) ≤ n) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ => longRefutationProbability (m n) n (Nat.clog 2 (m n))
        (Real.exp (c * (n : ℝ) ^ (1 - ε n)))) atTop (nhds 1)) ∧
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n : ℕ => longRefutationProbability (m n) n (Nat.clog 2 (m n))
        (Real.exp ((n : ℝ) ^ (1 - η)))) atTop (nhds 1)

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted
