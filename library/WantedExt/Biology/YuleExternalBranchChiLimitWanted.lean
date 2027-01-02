/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.YuleExternalBranches
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

namespace WantedExt.Biology.YuleExternalBranchChiLimitWanted

open Filter
open WantedExt.Biology.SpeciationCountsWanted
open WantedExt.Biology.YuleExternalBranchesWanted
open scoped BigOperators Interval Topology

/-- **Chi limit law of the $k$th longest external branch of a Yule history.**
Fix an integer $k \ge 1$, with rank $1$ denoting the longest length. In a uniform split
history with $n$ leaves, let $\ell_k$ be the $k$th largest distinct rank of a parent of
a leaf, or $0$ if there are fewer than $k$ such ranks. As $n \to \infty$, the distribution
function of $X_{n,k}=(n-\ell_k)/\sqrt{n/2}$ converges everywhere to that of $\chi(2k)$.
Its limiting density is $\frac{x^{2k-1}e^{-x^2/2}}{2^{k-1}(k-1)!}$ for $x \ge 0$ and
zero for $x<0$. For every integer $m \ge 1$,
$\mathbb E[X_{n,k}^m] \to 2^{m/2}\frac{\Gamma(m/2+k)}{\Gamma(k)}$.

Writing $B=\binom{2k}{k}$, one has $\mathbb E[\ell_k]\sim n$,
$\frac{n-\mathbb E[\ell_k]}{\sqrt{n/2}}\to\frac{\sqrt{2\pi}\,kB}{4^k}$, and
$\operatorname{Var}(\ell_k)\sim\left(k-\frac{\pi k^2 B^2}{16^k}\right)n$.
For $k=1$ the limit is the Rayleigh distribution of scale $1$, and
$\operatorname{Var}(\ell_1)\sim(1-\pi/4)n$.

Source: Filippo Disanto and Michael Fuchs, “Distribution of External Branch Lengths in
Yule Histories,” The Electronic Journal of Combinatorics 30 (2023), P3.23,
doi:10.37236/11438. -/
theorem_wanted kth_longest_external_branch_chi_limit (k : ℕ) (_hk : 1 ≤ k) :
    let ell : (n : ℕ) → SplitHistory n → ℕ := fun n h =>
      ((externalLengths n (yuleTree n h))[k - 1]?).getD 0
    let scale : ℕ → ℝ := fun n => Real.sqrt ((n : ℝ) / 2)
    let X : (n : ℕ) → SplitHistory n → ℝ := fun n h =>
      ((n : ℝ) - (ell n h : ℝ)) / scale n
    let F : ℕ → ℝ → ℝ := fun n t => yuleProb n (fun h => X n h ≤ t)
    let avg : (n : ℕ) → (SplitHistory n → ℝ) → ℝ := fun n f =>
      (∑ h : SplitHistory n, f h) / ((n - 1).factorial : ℝ)
    let μ : ℕ → ℝ := fun n => avg n (fun h => (ell n h : ℝ))
    let V : ℕ → ℝ := fun n => avg n (fun h => ((ell n h : ℝ) - μ n) ^ 2)
    let B : ℝ := ((2 * k).choose k : ℝ)
    (∀ t : ℝ, Tendsto (fun n : ℕ => F n t) atTop
      (𝓝 (if t < 0 then 0 else
        ∫ x in (0 : ℝ)..t,
          x ^ (2 * k - 1) * Real.exp (-(x ^ 2) / 2) /
            ((2 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ))))) ∧
    (∀ m : ℕ, 1 ≤ m →
      Tendsto (fun n : ℕ => avg n (fun h => (X n h) ^ m)) atTop
        (𝓝 ((2 : ℝ) ^ ((m : ℝ) / 2) * Real.Gamma ((m : ℝ) / 2 + (k : ℝ)) /
          Real.Gamma (k : ℝ)))) ∧
    Tendsto (fun n : ℕ => μ n / (n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) - μ n) / scale n) atTop
      (𝓝 (Real.sqrt (2 * Real.pi) * (k : ℝ) * B / (4 : ℝ) ^ k)) ∧
    Tendsto (fun n : ℕ => V n /
      (((k : ℝ) - Real.pi * (k : ℝ) ^ 2 * B ^ 2 / (16 : ℝ) ^ k) * (n : ℝ)))
      atTop (𝓝 1) ∧
    (k = 1 →
      (∀ t : ℝ, Tendsto (fun n : ℕ => F n t) atTop
        (𝓝 (if t < 0 then 0 else 1 - Real.exp (-(t ^ 2) / 2)))) ∧
      Tendsto (fun n : ℕ => V n / ((1 - Real.pi / 4) * (n : ℝ))) atTop (𝓝 1))

end WantedExt.Biology.YuleExternalBranchChiLimitWanted
