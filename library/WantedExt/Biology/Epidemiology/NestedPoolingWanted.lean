/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NestedPooling
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Optimal pool sizes for nested group testing

The comparison is over all depths, with no bound on the initial pool size. The four candidate
families are written in terms of pool sizes, not the ratios read from the smallest pool up.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.NestedPooling

open scoped Asymptotics Topology

/-- **Cost and optimal strategies for nested pooling.** Suppose infection indicators are
independent with common prevalence $0 < p < 1$, and put $q = 1-p$. Test the initial pool,
then all children of every pool containing an infection, ending with individual tests.
For positive pool sizes $m_1 > \cdots > m_k$ with each dividing its predecessor, write
$(a,b)$ for successive sizes, appending a final $1$. The expected tests per person equal both
$1/m_1 + \sum (1-q^a)/b$ and $1 + \sum (1/a-q^a/b)$. With no pools it is $1$.

At or above $1-3^{-1/3}$, individual testing minimises this cost. At or below the threshold,
a minimum is attained by one of four lists: the powers of three at depth
$k_3 = \lfloor\log_3(1/|\log_3 q|)\rfloor$, a top size $4\cdot 3^n$ followed by $n$ powers
of three, the $n+1$ sizes $2\cdot 3^i$ for $i=n,\ldots,0$, or that last list with
$8\cdot 3^n$ prepended, for a nonnegative integer $n$.

In this lower range, with $L = \log(1/p)$ and $c = 3/\log 3$, the powers of three at depth
$k_3$ cost at most $cpL+6p$ per person and differ from the optimum in absolute value by at
most $(c-e)pL+12p+4p^2L$. The optimal cost is $O(p\log(1/p))$ as $p$ decreases to zero.

Source: [I. Armendáriz, P. A. Ferrari, D. Fraiman, J. M. Martínez and S. Ponce Dawson,
*Group Testing With Nested Pools* (IEEE Transactions on Information Theory 68 (2022),
pp. 1119–1132; Proposition 2.1, Theorem 3.1, Propositions 3.1–3.2, (3.31) and Theorem 5.1,
numbering as in arXiv:2005.13650)][armendariz2022nested] (not read; unverified). -/
public theorem_wanted optimal_nested_pool_sizes :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      let q := 1 - p
      let threshold := 1 - (3 : ℝ) ^ (-(1 : ℝ) / 3)
      (∀ m, IsStrategy m →
        expectedCost p m = 1 / (m.headD 1 : ℝ) +
          ((splits m).map fun (a, b) => (1 - q ^ a) / b).sum ∧
        expectedCost p m = 1 + ((splits m).map fun (a, b) => 1 / (a : ℝ) - q ^ a / b).sum) ∧
      (threshold ≤ p → expectedCost p [] = optimalCost p) ∧
      (p ≤ threshold →
        let k₃ := ⌊Real.logb 3 (1 / |Real.logb 3 q|)⌋₊
        let d := expectedCost p (geometricPools 3 k₃)
        let L := Real.log (1 / p)
        (∃ m, IsStrategy m ∧ expectedCost p m = optimalCost p ∧
          (m = geometricPools 3 k₃ ∨ ∃ n : ℕ,
            m = (4 * 3 ^ n) :: geometricPools 3 n ∨
            m = geometricPools 2 (n + 1) ∨
            m = (8 * 3 ^ n) :: geometricPools 2 (n + 1))) ∧
        d ≤ 3 / Real.log 3 * p * L + 6 * p ∧
        |d - optimalCost p| ≤
          (3 / Real.log 3 - Real.exp 1) * p * L + 12 * p + 4 * p ^ 2 * L)) ∧
    optimalCost =O[𝓝[>] 0] (fun p => p * Real.log (1 / p))

end Domains.Biology.Epidemiology.NestedPooling
