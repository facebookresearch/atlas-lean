/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Notation
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain

/-!
# Mixing posets

For a positive integer `k`, a partial order is `k`-mixing when `k` chains, which may overlap, cover
it and every set of its elements meets many of them: at least twice the square root of the size of
the set.

## Main definitions

* `IsMixing V k`: the partial order `V` is `k`-mixing, for a positive integer `k`.
* `isMixing_iff`: the definition of `IsMixing`, for importers.
-/

public section

namespace MathlibExt.Order.MixingPoset

/-- For a positive integer $k$, a partial order $V$ is *$k$-mixing* if there is a family
$C_1, \ldots, C_k$ of subsets of $V$, indexed by $\{1, \ldots, k\}$, such that each $C_i$ is a
chain (any two of its elements are comparable), the $C_i$ cover $V$ (they need not be disjoint),
and every subset $U \subseteq V$ meets at least $2\sqrt{|U|}$ of them, counted by index:
$|\{i : C_i \cap U \ne \varnothing\}| \ge 2\sqrt{|U|}$. Here $|U|$ is the number of elements of $U$,
taken to be $0$ when $U$ is infinite.

Source: [A. R. Karlin, S. Oveis Gharan and R. Weber, *A Simply Exponential Upper Bound on the
Maximum Number of Stable Matchings* (§2, Definitions 2.1 and 2.2, p. 4, and Definition 2.4,
p. 5)][karlin2017stableV2]. -/
def IsMixing (V : Type*) [PartialOrder V] (k : ℕ+) : Prop :=
  ∃ C : Fin k → Set V, (∀ i, IsChain (· ≤ ·) (C i)) ∧ ⋃ i, C i = Set.univ ∧
    ∀ U : Set V, 2 * Real.sqrt U.ncard ≤ ({i | (C i ∩ U).Nonempty}.ncard : ℝ)

/-- For a positive integer $k$, a partial order $V$ is $k$-mixing exactly when some family
$C_1, \ldots, C_k$ of chains covers $V$ and every subset $U \subseteq V$ meets at least
$2\sqrt{|U|}$ of them, counted by index: $|\{i : C_i \cap U \ne \varnothing\}| \ge 2\sqrt{|U|}$,
with $|U|$ taken to be $0$ when $U$ is infinite. -/
theorem isMixing_iff {V : Type*} [PartialOrder V] {k : ℕ+} :
    IsMixing V k ↔ ∃ C : Fin k → Set V, (∀ i, IsChain (· ≤ ·) (C i)) ∧ ⋃ i, C i = Set.univ ∧
      ∀ U : Set V, 2 * Real.sqrt U.ncard ≤ ({i | (C i ∩ U).Nonempty}.ncard : ℝ) :=
  Iff.rfl

end MathlibExt.Order.MixingPoset
