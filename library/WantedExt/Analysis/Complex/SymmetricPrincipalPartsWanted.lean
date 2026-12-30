/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import MathlibExt.Analysis.Complex.MittagLeffler

/-! # Symmetric sums of simple principal parts at the integers -/

namespace WantedExt.Analysis.SymmetricPrincipalPartsWanted

open Filter Topology
open MathlibExt.Analysis.Complex.MittagLefflerWanted (principalPart)

/-- **Symmetric pairing of principal parts at the integers.** For every complex number
$z \notin \mathbb Z$, the family $(1/(z-p))_{p\in\mathbb Z}$ has no unordered sum. For such
$z$ and every integer $N \ge 0$ the symmetric partial sum is

$$S_N(z) = \frac1z + \sum_{n=1}^N \left(\frac1{z-n}+\frac1{z+n}\right)
= \frac1z + \sum_{n=1}^N \frac{2z}{z^2-n^2}.$$

Without any correction terms, these sums converge uniformly on every compact subset of
$\mathbb C \setminus \mathbb Z$ to a single function $f$ meromorphic on $\mathbb C$ and analytic
outside $\mathbb Z$. Each integer $p$ is a simple pole: on a punctured neighbourhood of $p$,
$f(z)-1/(z-p)$ agrees with a function analytic at $p$. No value of $f(p)$ is prescribed.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10 (November 5, 2026), §9.4,
Example 9.4.2, printed pp. 218–219, and Exercise 9.4.1, p. 219. -/
theorem_wanted symmetric_pairing_at_integers :
    let S := fun (N : ℕ) (z : ℂ) => 1 / z + ∑ n ∈ Finset.range N, cotTerm z n
    (∀ z ∈ Complex.integerComplement, ¬ Summable (fun p : ℤ => 1 / (z - p))) ∧
    (∀ z ∈ Complex.integerComplement, ∀ N : ℕ,
      S N z = 1 / z + ∑ n ∈ Finset.range N, 2 * z / (z ^ 2 - (n + 1 : ℂ) ^ 2)) ∧
    ∃ f : ℂ → ℂ,
      (∀ K : Set ℂ, IsCompact K → K ⊆ Complex.integerComplement →
        TendstoUniformlyOn S f atTop K) ∧
      (∀ z, MeromorphicAt f z) ∧
      (∀ z ∈ Complex.integerComplement, AnalyticAt ℂ f z) ∧
      ∀ p : ℤ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (p : ℂ) ∧
        (fun z => f z - principalPart p (Finsupp.single 0 1) z) =ᶠ[𝓝[≠] (p : ℂ)] g

end WantedExt.Analysis.SymmetricPrincipalPartsWanted
