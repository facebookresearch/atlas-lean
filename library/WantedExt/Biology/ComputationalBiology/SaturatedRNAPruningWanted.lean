/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Biology.ComputationalBiology.SaturatedRNAPruning

/-!
# Asymptotic pruning order of saturated RNA secondary structures

Deferred statements for the generating-function cubic of saturated RNA secondary structures
(Clote, Kranakis, Krizanc, and Salvy 2009; quoted in Jin and Nebel 2011, §1) and for the
asymptotic expected Waterman pruning order and exponential tail concentration (Jin and Nebel
2011, §2, Theorems 2.1–2.2, and §3).

In `saturated_pruning_order`, the mean-order error bound is stated as
`meanOrder n - Real.logb 4 n =O[Filter.atTop] (fun _ => (1 : ℝ))`, matching the `O(1)`
transfer remainder actually established by the singularity analysis of Jin and Nebel (§3),
rather than the printed relative error `O(log₂ n / n)` of Theorem 2.1.

## References

- [P. Clote, E. Kranakis, D. Krizanc, and B. Salvy, *Asymptotics of Canonical and Saturated
  RNA Secondary Structures*][clote2009saturated]
- [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
  (§§1–3)][jin2011expected]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SaturatedRNAPruningWanted

open Domains.Biology.ComputationalBiology.SaturatedRNAPruning

/-- The positive-length ordinary generating function
$S(z) \in \mathbb{Z}\llbracket z \rrbracket$ of saturated RNA secondary structures
(noncrossing partial matchings with no arc joining adjacent positions, to which no such arc
can be added) satisfies the cubic functional equation
$-S(z)^3 z^4 - S(z)^2 z^2 (z^2 - 2) + S(z)(z^2 - 1) + z(1 + z) = 0$.

Source: [P. Clote, E. Kranakis, D. Krizanc, and B. Salvy, *Asymptotics of Canonical and
Saturated RNA Secondary Structures*][clote2009saturated]; also cited in
[E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2011expected]. -/
theorem_wanted saturated_series_cubic :
    let z := PowerSeries.X (R := ℤ);
    -(series ^ 3) * z ^ 4 - series ^ 2 * z ^ 2 * (z ^ 2 - 2) +
      series * (z ^ 2 - 1) + z * (1 + z) = 0

/-- For saturated RNA secondary structures (noncrossing partial matchings with no arc joining
adjacent positions, to which no such arc can be added) of length $n$ under the uniform
distribution, the expected Waterman pruning order $\mathbb{E}\,\xi_n$ satisfies
$\mathbb{E}\,\xi_n - \log_4 n = O(1)$ as $n \to \infty$, and for every $\beta > 0$ there
exist constants $C > 0$ and $N \in \mathbb{N}$ such that for all $n \ge N$ and every real
$x \in [0, (\tfrac{1}{2} - \beta)\log_4 n]$, the deviation probability
$\mathbb{P}(|\xi_n - \mathbb{E}\,\xi_n| \ge x)$ is at most $C \cdot 2^{-x}$.
Theorem 2.1 as printed claims
$\mathbb{E}\,\xi_n = \log_4 n\,(1 + O(\log_2 n / n))$, while the transfer step at the
end of §3 yields the $O(1)$ remainder stated here.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§§2–3, Theorems 2.1–2.2)][jin2011expected]. -/
theorem_wanted saturated_pruning_order :
    ((fun n : ℕ => meanOrder n - Real.logb 4 n) =O[Filter.atTop]
      (fun _ : ℕ => (1 : ℝ))) ∧
    (∀ β : ℝ, 0 < β → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
      0 ≤ x → x ≤ (1 / 2 - β) * Real.logb 4 n → deviation n x ≤ C * (2 : ℝ) ^ (-x))

end WantedExt.Biology.ComputationalBiology.SaturatedRNAPruningWanted
