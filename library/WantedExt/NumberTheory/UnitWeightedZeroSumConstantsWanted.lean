/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Additive.ConsecutiveOrthogonal
public import MathlibExt.Combinatorics.Additive.ConsecutiveZeroSum
public import MathlibExt.Combinatorics.Additive.DavenportElementaryTwo
public import MathlibExt.Combinatorics.Additive.DavenportModuleProd
public import MathlibExt.NumberTheory.EvenIntersectionSubset
public import MathlibExt.NumberTheory.UnitWeightedZeroSumOfDivPrime
public import MathlibExt.NumberTheory.UnitWeightedZeroSumOfEvenUnits
public import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity
public import MathlibExt.NumberTheory.WeightedZeroSumCosets
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import MathlibExt.Combinatorics.Additive.ConsecutiveIntervalWeights
public import MathlibExt.Combinatorics.Additive.ConsecutiveWeightedZeroSumModuleProd
public import MathlibExt.NumberTheory.UnitWeightedConsecutiveExtremalHalves
public import MathlibExt.NumberTheory.ConsecutiveOddWeights
public import MathlibExt.NumberTheory.WeightOrthogonal
public import MathlibExt.NumberTheory.PowerWeightedDavenportPrime
public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsExistsUnitWeightedZeroSumCard
public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsGaoUnitConstantOfEven
public import MathlibExt.NumberTheory.UnitWeightedZeroSumConstantsUnitEquivProfileOfEExtremal

/-!
# Weighted zero-sum free pairs over fields

The length `2` does not belong to the Davenport set for weights in a proper subgroup of a
field's multiplicative group. The same nonmembership holds for the `k`-th powers of units
modulo a prime `p` when `k ≥ 2` and `p ≡ 1 (mod k)`. In each case, some pair has no nonempty
weighted zero-sum subsequence.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence; `D_A(M)` is its least element. -/
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` is a `U(n)`-weighted zero-sum sequence (all terms used). -/
local notation "IsUnitWeightedZeroSum" n:max x:max =>
  ∃ a : _ → ZMod n, (∀ i, IsUnit (a i)) ∧ ∑ i, a i * x i = 0

set_option quotPrecheck false in
/-- `x : Fin k → ZMod n` has a `U(n)`-weighted zero-sum subsequence of length `L`. -/
local notation "HasUnitWeightedZeroSumOfCard" n:max L:max x:max =>
  ∃ I : Finset _, I.card = L ∧
    ∃ a : _ → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0

set_option quotPrecheck false in
/-- The `ℕ`-indexed sequence `x` of length `L` in `ℤ_n` has no `U(n)`-weighted zero-sum
subsequence of consecutive terms. -/
local notation "NoConsecutiveUnitWeightedZeroSum" n:max L:max x:max =>
  ¬ ∃ s t : ℕ, s ≤ t ∧ t < L ∧ ∃ a : ℕ → ZMod n,
    (∀ i ∈ Finset.Icc s t, IsUnit (a i)) ∧ ∑ i ∈ Finset.Icc s t, a i * x i = 0

/-- **Weighted zero-sum free pairs for a proper subgroup of $F^\times$.** Let $F$ be a field and
$A$ a proper subgroup of the multiplicative group $F^\times$. Then some sequence $x_1, x_2$ in
$F$ has no $A$-weighted zero-sum subsequence: there is no nonempty $I \subseteq \{1, 2\}$ with
weights $a_i \in A$ for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$.

Hence the weighted Davenport constant $D_A(F)$, the least positive $k$ such that every sequence
of length $k$ in $F$ has an $A$-weighted zero-sum subsequence, is at least $3$ when it exists.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 7.7 (`integers-2024-A38-cor-7-7`). -/
public theorem_wanted davenport_proper_subgroup_ge_three {F : Type*} [Field F]
    (A : Subgroup Fˣ) (hA : A ≠ ⊤) :
    2 ∉ davenportSet F F (((↑) : Fˣ → F) '' A)

/-- **Weighted zero-sum free pairs for $k$-th power weights modulo a prime.** Let $k \ge 2$, let
$p$ be a prime with $p \equiv 1 \pmod k$, and let $U(p)^k = \{u^k : u \in \mathbb{Z}_p^\times\}$.
Then some sequence $x_1, x_2$ in $\mathbb{Z}_p$ has no $U(p)^k$-weighted zero-sum subsequence:
there is no nonempty $I \subseteq \{1, 2\}$ with weights $a_i \in U(p)^k$ for $i \in I$ such that
$\sum_{i \in I} a_i x_i = 0$.

Hence the weighted Davenport constant $D_{U(p)^k}(p)$, the least positive $k'$ such that every
sequence of length $k'$ in $\mathbb{Z}_p$ has a $U(p)^k$-weighted zero-sum subsequence, is at
least $3$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 7.8 (`integers-2024-A38-cor-7-8`). -/
public theorem_wanted davenport_unit_pow_ge_three {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : p % k = 1) :
    2 ∉ davenportSet (ZMod p) (ZMod p) {x : ZMod p | ∃ u : ZMod p, IsUnit u ∧ x = u ^ k}

end

end MetaMathlibExt
