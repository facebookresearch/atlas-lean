/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# The shifted coefficient block for a subresultant

`Polynomial.subresultantShiftedCoeffBlock` is the rectangular coefficient block of the
subresultant matrix, with one row per shifted polynomial.
-/

namespace Polynomial

/-- Over a commutative ring with identity, let $f,g$ have degrees $m,n$ and let
$0 ≤ d < \min(m,n)$, also allowing $d = \min(m,n)$ if $m ≠ n$. These degree and order
conditions restrict the domain; the indices depend only on $m,n,d$.

For $N = m+n-2d$, the order-$d$ shifted coefficient block has $N$ rows and $N-1$ columns.
Its rows are the shifts $X^s f$ for $s$ decreasing from $n-d-1$ to zero, then $X^t g$ for
$t$ decreasing from $m-d-1$ to zero. A block of size zero contributes no rows. Columns give
the coefficients at degrees $k$ decreasing from $m+n-d-1$ to $d+1$, with no columns if $N=1$.
The entries are the coefficients of $f$ at $k-s$ and of $g$ at $k-t$, respectively, taken
as zero for indices outside the corresponding degree range.

Source: [Carlos D’Andrea, Hoon Hong, Teresa Krick, and Agnes Szanto,
*An Elementary Proof of Sylvester’s Double Sums for Subresultants*, Journal of Symbolic
Computation 42 (2007), 290–297, doi:10.1016/j.jsc.2006.09.003
(arXiv:math/0604418v2, §2, p. 2, formula (1))][dandrea2007double] (not read; unverified). -/
public abbrev subresultantShiftedCoeffBlock {R : Type*} [CommRing R] (f g : R[X]) {m n : ℕ}
    (d : ℕ) (_hf : f.degree = m) (_hg : g.degree = n)
    (_hd : d < min m n ∨ d = min m n ∧ m ≠ n) :
    Matrix (Fin (m + n - 2 * d)) (Fin (m + n - 2 * d - 1)) R :=
  -- Sylvester columns start with the shifts of g, then those of f, each in ascending order.
  (sylvester f g m n).transpose.submatrix
    (fun i => if h : i.val < n - d then ⟨m + (n - d - 1 - i.val), by omega⟩
      else ⟨m + n - 2 * d - 1 - i.val, by omega⟩)
    (fun j => ⟨m + n - d - 1 - j.val, by omega⟩)

end Polynomial
