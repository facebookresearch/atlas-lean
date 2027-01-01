/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.PNat.Basic

open Filter Topology
open scoped ENNReal

namespace WantedExt.Analysis.SequenceLpNormLimitWanted

/-- **The large-exponent limit of the norms of a summable-power sequence.** Let
$a = (a_j)_{j \ge 1}$ be a complex sequence and let $p_0$ be a real number with $1 \le p_0$.
If $\sum_{j \ge 1} |a_j|^{p_0} < \infty$, then $a \in \ell^p(\mathbb N)$ for every
$p_0 \le p \le \infty$, and
$\lim_{p \to \infty} (\sum_{j \ge 1} |a_j|^p)^{1/p} = \sup_{j \ge 1} |a_j|$.
The limit is through finite real exponents, and the supremum is the $\ell^\infty$ norm.

Source: Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate
Studies in Mathematics 157 (2014), §0.2, Problem 0.16, printed p. 20; the sequence norms
are defined in (0.25) and (0.28), pp. 15–16,
https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=32. -/
public theorem_wanted memℓp_and_tendsto_norm_atTop (a : ℕ+ → ℂ) (p₀ : ℝ)
    (hp₀ : 1 ≤ p₀) (ha : Summable (fun j : ℕ+ => ‖a j‖ ^ p₀)) :
    (∀ p : ℝ≥0∞, ENNReal.ofReal p₀ ≤ p → Memℓp a p) ∧
      Tendsto (fun p : ℝ => (∑' j : ℕ+, ‖a j‖ ^ p) ^ (1 / p))
        atTop (𝓝 (⨆ j : ℕ+, ‖a j‖))

end WantedExt.Analysis.SequenceLpNormLimitWanted
