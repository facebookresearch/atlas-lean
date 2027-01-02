/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

public section

namespace WantedExt.Algebra.LaguerreNewtonPolygonSlopeWanted

open scoped BigOperators

/-- **A Laguerre Newton polygon edge of slope $1/p$.** Let $n\ge 1$ and $r\ge 0$
be integers, and let $p$ be a prime satisfying $n/2<p<n-2$ and $r<p$.
Write $P_{n,r}(x)=\sum_{j=0}^{n} b_j x^{n-j}$, where
$b_j=\binom{n}{j}\prod_{i=1}^{j}(r+i)$ and the empty product is $1$.
For $b>0$, let $v_p(b)$ be the largest nonnegative integer $e$ such that $p^e$ divides $b$.
The lower convex hull of the points $(j,v_p(b_j))$, indexed from left to right by
$0\le j\le n$, has an edge of slope $1/p$. Equivalently, the minimum of
$p\,v_p(b_j)-j$ on these indices is attained at two distinct indices.

Source: Ankita Jindal, Shanta Laishram and Ritumoni Sarma, “Irreducibility and Galois
groups of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$”, Journal of Number
Theory 183 (2018), 388–406, doi:10.1016/j.jnt.2017.08.003; locations in
arXiv:1901.01071v1, Definition 3 and the proof of Lemma 3.7. -/
theorem_wanted exists_edge_slope_one_div_prime (n r p : ℕ)
    (_hn : 1 ≤ n) (_hp : p.Prime) (_hlo : n < 2 * p)
    (_hhi : p + 2 < n) (_hr : r < p) :
    let b : ℕ → ℕ := fun j =>
      n.choose j * (∏ i ∈ Finset.range j, (r + (i + 1)))
    let P : Polynomial ℕ :=
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (b j) * Polynomial.X ^ (n - j)
    let offset : ℕ → ℤ := fun j =>
      (p : ℤ) * (padicValNat p (P.coeff (n - j)) : ℤ) - (j : ℤ)
    ∃ a c : ℕ, a < c ∧ c ≤ n ∧ offset a = offset c ∧
      ∀ j : ℕ, j ≤ n → offset a ≤ offset j

end WantedExt.Algebra.LaguerreNewtonPolygonSlopeWanted
