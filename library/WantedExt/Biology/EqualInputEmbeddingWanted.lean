/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
public import Domains.Biology.Phylogenetics.EqualInputEmbedding

/-!
# Embeddability of equal-input Markov matrices

A real $d \times d$ Markov matrix $M$ is *embeddable* if $M = e^Q$ for a Markov generator $Q$, a
matrix with nonnegative off-diagonal entries and zero row sums. For a row $(c_1, \dots, c_d)$ of
nonnegative numbers with parameter sum $c = c_1 + \dots + c_d$, the equal-input matrix is
$M_C = (1 - c)\,\mathbb{1} + C$, where $C$ is the matrix whose rows all equal $(c_1, \dots, c_d)$.
This module defines both and states the results of Baake and Sumner on the embeddability of
equal-input matrices in every dimension: necessary conditions for embeddability, the structure of
$M_C$, its embeddability with an equal-input generator, the dichotomy between even and odd
dimensions, the monoid of embeddable equal-input matrices, and a characterization of equal-input
generators.

## Main definitions

* `IsEmbeddable M`: the real square matrix `M` is the exponential of a Markov generator
  (`ProbabilityTheory.IsRateMatrix`).
* `equalInputMatrix c`: the equal-input matrix $M_C$ of the row `c`.

## Main statements

* `equalInput_embeddability`: the necessary conditions, the structure of $M_C$, and, for $d \ge 2$,
  the four items and the closing statement of the theorem on equal-input embeddability.

## Implementation notes

Matrices are real, indexed by `Fin d`, and `NormedSpace.exp` is the matrix exponential. A spectrum
is that of the complexified matrix (`Matrix.map` by `Complex.ofReal`), as a subset of $\mathbb{C}$,
and the algebraic multiplicity of a real eigenvalue is its multiplicity as a root of the
characteristic polynomial. For $0 < c < 1$, the logarithm series
$\sum_{k \ge 1} (-1)^{k+1}(M_C-\mathbb{1})^k/k$ converges entrywise to the equal-input generator
in Eq. (10). For $c=0$ and nonnegative row parameters, $M_C=\mathbb{1}$ and the generator is zero.
An equal-input generator is a matrix $B - b\,\mathbb{1}$, where
$B$ has equal rows $(b_1, \dots, b_d)$ with $b_i \ge 0$ and $b = b_1 + \dots + b_d$. A Markov
matrix is a row-stochastic matrix (`Matrix.rowStochastic`).

The source states in its Theorem 4.6 that further embeddable equal-input matrices exist for odd
$d$, and exhibits one for $d = 3$ (Example 4.3). For every odd $d$, a circulant generator $Q$ whose
eigenvalues other than $0$ are $-s \pm i\pi$ (half of them with each sign) has nonnegative
off-diagonal entries for $s$ large, and
$e^Q = \mathbb{1} + (1 + e^{-s})\,(\tfrac1d E - \mathbb{1})$, with $E$ the matrix of ones, is a
constant-input matrix with $c = 1 + e^{-s} > 1$; this argument is not from the source.

## References

* M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020), 262–299,
  doi:10.1016/j.laa.2020.02.016 (not read); numbering of arXiv:1903.08736v2 (the version read):
  Proposition 2.1 (p. 2), and Section 4 (pp. 13–17): Fact 4.1, Eqs. (8)–(11), Proposition 4.2,
  Example 4.3, Lemma 4.5, Theorem 4.6, Corollaries 4.7 and 4.9.
-/

@[expose] public section

namespace WantedExt.Biology.EqualInputEmbeddingWanted

open ProbabilityTheory Polynomial

/-! ### Examples -/

-- The equal-input matrix of the zero row is the identity.
example : equalInputMatrix (fun _ : Fin 3 => (0 : ℝ)) = 1 := by
  ext i j
  simp [equalInputMatrix]

-- The equal-input matrix of the row `(1 / 4, 1 / 4)` in dimension `2`.
example : equalInputMatrix ![(1 / 4 : ℝ), 1 / 4] = !![3 / 4, 1 / 4; 1 / 4, 3 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [equalInputMatrix, Fin.sum_univ_two]

-- The identity matrix is embeddable, as the exponential of the zero generator.
example (d : ℕ) : IsEmbeddable (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨0, ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩, NormedSpace.exp_zero⟩

-- An equal-input generator is a Markov generator.
example (d : ℕ) (b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i) :
    IsRateMatrix ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [Matrix.one_apply_ne hij, hb j]
  · simp [Finset.sum_sub_distrib, Matrix.one_apply]

end WantedExt.Biology.EqualInputEmbeddingWanted
