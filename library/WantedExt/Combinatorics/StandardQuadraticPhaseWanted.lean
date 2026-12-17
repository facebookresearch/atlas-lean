/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import MathlibExt.Analysis.ScalarCalculus

namespace MetaMathlibExt

@[expose] public section

open scoped BigOperators
open MeasureTheory

def quadraticPhaseMultiIndices (m L : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (L + 1)).filter
    (fun α => ∑ j, α j ≤ L)

noncomputable def quadraticPhaseGaussianMoment (m : ℕ) (α : Fin m → ℕ) : ℝ :=
  if ∃ j, Odd (α j) then 0
  else Real.pi ^ ((m : ℝ) / 2) *
    ∏ j, (Nat.factorial (α j) : ℝ) /
      ((4 : ℝ) ^ (α j / 2) * (Nat.factorial (α j / 2) : ℝ))

/-- **Expansion for the standard quadratic phase.** Let $m \ge 1$, let
$N \subseteq \mathbb R^m$ be a compact neighbourhood of $0$, and let
$A : \mathbb R^m \to \mathbb C$ be real analytic on an open set $U$ containing $N$.
Let $p$ be a real Taylor series for $A$ at $0$, with monomial coefficients
$a_\alpha$: for every $n$ and $x$, its homogeneous term is
$p_n(x,\ldots,x)=\sum_{|\alpha|=n}a_\alpha x^\alpha$.
Write $|\alpha|=\sum_j\alpha_j$ and $S(x)=\sum_j x_j^2$.
For every $L \in \mathbb N$, as the real parameter $\lambda \to +\infty$,
with respect to ordinary Lebesgue volume,
$$\int_N A(x)e^{-\lambda S(x)}\,dx
=\sum_{|\alpha|\le L}a_\alpha\beta_\alpha\lambda^{-(m+|\alpha|)/2}
+O\bigl(\lambda^{-(m+L+1)/2}\bigr).$$
Here $\beta_\alpha=0$ if some $\alpha_j$ is odd, and
$\beta_{2b}=\pi^{m/2}\prod_j(2b_j)!/(4^{b_j}b_j!)$ for $b\in\mathbb N^m$.
The remainder is a complex-valued `Asymptotics.IsBigO` at `Filter.atTop`;
all half-exponents are real numbers.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition,
Cambridge University Press, 2024, §5.1, Theorem 5.1, printed p. 131;
§5.2, Proposition 5.6, Corollary 5.7 and proof of Theorem 5.1,
printed pp. 135–137.
https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=131
-/
theorem_wanted standard_quadratic_phase_expansion
    (m : ℕ) (hm : 1 ≤ m) (N U : Set (Fin m → ℝ))
    (hNcompact : IsCompact N) (hNnhds : N ∈ nhds (0 : Fin m → ℝ))
    (hUopen : IsOpen U) (hNU : N ⊆ U)
    (A : (Fin m → ℝ) → ℂ) (hA : AnalyticOnNhd ℝ A U)
    (a : (Fin m → ℕ) → ℂ)
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) ℂ)
    (hTaylor : HasFPowerSeriesAt A p 0)
    (hcoeff : ∀ (n : ℕ) (x : Fin m → ℝ),
      p n (fun _ => x) =
        ∑ α ∈ (quadraticPhaseMultiIndices m n).filter (fun α => ∑ j, α j = n),
          a α * ∏ j, (x j : ℂ) ^ (α j)) :
    ∀ L : ℕ, Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ =>
        (∫ x in N, A x * (Real.exp (-t * ∑ j, (x j) ^ 2) : ℂ)
          ∂MeasureTheory.volume) -
        ∑ α ∈ quadraticPhaseMultiIndices m L,
          a α * (quadraticPhaseGaussianMoment m α : ℂ) *
            (Real.rpow t (-((m : ℝ) + (∑ j, α j : ℕ)) / 2) : ℂ))
      (fun t : ℝ => Real.rpow t (-((m : ℝ) + (L : ℝ) + 1) / 2))

end

end MetaMathlibExt
