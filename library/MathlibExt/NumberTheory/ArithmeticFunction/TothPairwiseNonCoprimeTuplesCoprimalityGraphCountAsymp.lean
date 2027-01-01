/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityDensityIndependentSet
public import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityIndicatorMultiplicativity
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuples
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp
public import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqTsumMoebiusConv

/-!
# Counting tuples coprime along a graph

`MetaMathlibExt.coprimality_graph_count_asymp` bounds the error in the count by
a constant times `N^(k-1) (log N)^d`, where `d` is the maximum degree.

We adapt the prime expansion in `TothPairwiseNonCoprimeTuplesExactlyCoprimePairsCountAsymp`.
When rounding the factor at vertex `i`, only singleton edges incident to `i` contribute
a term of order `p^(-1-σ)`. All other nonempty edge sets cover at least two vertices
outside `i`, so their contribution is summable over primes.
-/

open Finset

namespace MetaMathlibExt

@[expose] public section

/-- **Asymptotic count of tuples coprime along the edges of a graph.** Let $k \ge 2$ and let $E$
be a set of pairs $(i, j)$ with $0 \le i < j < k$, the edge set of a graph $G$ on the vertices
$0, \dots, k-1$. Let $d_G$ be the maximum degree of $G$, that is, the largest number of pairs in
$E$ that contain a single vertex; let $\delta_G$ be the coprimality indicator and $A_G$ the
coprimality density of $G$. Then there is a real constant $C$ such that for every integer
$N \ge 2$,
$$\Bigl|\sum_{n \in \{1, \dots, N\}^k} \delta_G(n) - A_G N^k\Bigr| \le C N^{k-1} (\log N)^{d_G}.$$

Source: László Tóth, *On the Asymptotic Density of k-tuples of Positive
Integers with Pairwise Non-Coprime Components*, Journal of Integer Sequences 27
(2024), Article 24.8.5, Theorem 1 (`jis-2024-24.8.5-thm-1`). -/
public theorem coprimality_graph_count_asymp {k : ℕ} (hk : 2 ≤ k)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      |(∑ n ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
          (coprimalityIndicator E n : ℝ)) - coprimalityDensity E * (N : ℝ) ^ k|
        ≤ C * (N : ℝ) ^ (k - 1) *
          Real.log N ^ (univ.sup fun i : Fin k => (E.filter fun e => e.1 = i ∨ e.2 = i).card)
    := by
  exact coprimality_graph_count_asymp_of_degree_le hk E hE fun i =>
    le_sup (f := fun j : Fin k => (E.filter fun e => e.1 = j ∨ e.2 = j).card) (mem_univ i)

end

end MetaMathlibExt
