/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs

@[expose] public section

namespace WantedExt.Logic.UnboundedConsecutiveGapsWanted

/-- **Unbounded consecutive gaps predicate.** For $X \subseteq \mathbb{N} = \{0, 1, 2, \ldots\}$,
$\mathsf{U}_1(X)$ holds if, for every $k \in \mathbb{N}$, there are $a, b \in X$ with $a < b$,
$b - a \ge k$, and no element of $X$ strictly between $a$ and $b$.

Source: M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, "Undecidability of
a weak version of MSO+U", Logical Methods in Computer Science 16(1) (2020), paper 12,
doi:10.23638/LMCS-16(1:12)2020, arXiv:1807.08506v5, Section 1, definition of $\mathsf{U}_1$
preceding Example 1.1, p. 12:2. -/
public def_wanted unboundedConsecutiveGaps :
    { P : Set ℕ → Prop //
      ∀ X : Set ℕ, P X ↔ ∀ k : ℕ, ∃ a b : ℕ,
        a ∈ X ∧ b ∈ X ∧ a < b ∧ k ≤ b - a ∧ ∀ c ∈ X, ¬(a < c ∧ c < b) }

end WantedExt.Logic.UnboundedConsecutiveGapsWanted
