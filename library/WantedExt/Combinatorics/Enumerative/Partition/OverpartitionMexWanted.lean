/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMex
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexSum
public import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexInghamTauberian

/-!
# A minimal excludant over overpartitions (statements)

Statement-only targets from Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over
Overpartitions*, Journal of Integer Sequences 27 (2024), Article 24.7.1. `σ_r mex̄(n)` sums, over
the repo's `Nat.Overpartition n`,
the least positive integer occurring fewer than `r` times among the non-overlined parts;
`σmex̄ = σ_1 mex̄`. q-series are over ℂ with `‖q‖ < 1` and the repo `qPochhammerInfRaw`.
The quoted modular-form results (Theorems 14, 15, 18 and Proposition 17) are not stated.

Proved and moved to
`MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionMexInghamTauberian`:
`ingham_tauberian`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter
open QPochhammer

/--
**Density of overpartition r-mex sums divisible by powers of two.** Let $m$, $e$ and $k$ be
natural numbers with $k \ge 1$, let $r = 2^m 3^e$, and let
$\sigma_r\overline{\mathrm{mex}}(n)$ be the sum over all overpartitions $\pi$ of $n$ of
$\overline{\mathrm{mex}}_r(\pi)$, the least positive integer occurring fewer than $r$ times among
the non-overlined parts of $\pi$. Then the natural numbers $n$ with
$2^k \mid \sigma_r\overline{\mathrm{mex}}(n)$ have natural density $1$: the number of such $n$
with $n \le X$, divided by $X$, tends to $1$ as $X \to \infty$.

Source: Victor Manuel R. Aricheta, Judy Ann L. Donato, *A Minimal Excludant over Overpartitions*,
Journal of Integer Sequences 27 (2024), Article 24.7.1, Theorem 8.
-/
public theorem_wanted sigmaMexOverpartition_power_density
    (m e k : ℕ) (hk : 1 ≤ k) :
    Tendsto
      (fun X : ℕ =>
        (((Finset.range (X + 1)).filter fun n =>
          Nat.ModEq (2 ^ k) (sigmaMexOverpartition (2 ^ m * 3 ^ e) n) 0).card : ℝ) /
          (X : ℝ))
      atTop (nhds 1)

end

end MetaMathlibExt
