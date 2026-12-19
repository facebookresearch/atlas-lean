/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

/-!
# Mertens' first theorem constant: definitions

The definition that the statements of
`WantedExt.NumberTheory.PrimeCounting.DusartMertensLogSumWanted`, and of the wanted modules
built on it, use, moved here unchanged so that their proofs can import it.
-/

open scoped BigOperators

namespace MetaMathlibExt

@[expose] public section

/-- **The constant in Mertens' first theorem.** With $p$ ranging over the primes and $\log$ the
natural logarithm, this is the real number
$$M = \lim_{n \to \infty} \Bigl(\sum_{p \le n} \frac{\log p}{p} - \log n\Bigr),$$
the limit taken over natural numbers $n$. -/
noncomputable def mertensConstant : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    (∑ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)),
      Real.log p / (p : ℝ)) - Real.log n)

end

end MetaMathlibExt
