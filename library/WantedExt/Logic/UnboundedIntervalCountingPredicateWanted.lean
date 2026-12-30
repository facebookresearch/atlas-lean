/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Disjoint
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs

@[expose] public section

namespace WantedExt.Logic.UnboundedIntervalCountingPredicateWanted

/-- **Unbounded interval counting predicate.** For $R, I \subseteq \mathbb{N} = \{0, 1, 2,
\ldots\}$,
the predicate $\mathsf{U}_2(R, I)$ holds iff $R$ is infinite, $R \cap I = \varnothing$ and, writing
$r_0 < r_1 < \cdots$ for the increasing enumeration of $R$, for every $k \in \mathbb{N}$ there is
$i \in \mathbb{N}$ with $|\{j \in I : r_i < j < r_{i+1}\}| \ge k$.

Source: M. Bojańczyk, L. Daviaud, B. Guillon, V. Penelle and A. V. Sreejith, "Undecidability of
a weak version of MSO+U", Logical Methods in Computer Science 16(1) (2020), paper 12,
doi:10.23638/LMCS-16(1:12)2020, arXiv:1807.08506v5, Section 2.1, definition of U₂ and Figure 1,
pp. 12:3–12:4. -/
public def_wanted unboundedIntervalCountingPredicate :
    { U : Set ℕ → Set ℕ → Prop //
      ∀ R I : Set ℕ, U R I ↔
        R.Infinite ∧ Disjoint R I ∧
          ∀ r : ℕ → ℕ, StrictMono r → Set.range r = R →
            ∀ k : ℕ, ∃ i : ℕ, k ≤ (Set.Ioo (r i) (r (i + 1)) ∩ I).ncard }

end WantedExt.Logic.UnboundedIntervalCountingPredicateWanted
