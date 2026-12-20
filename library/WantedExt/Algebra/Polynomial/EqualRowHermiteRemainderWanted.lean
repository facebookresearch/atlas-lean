/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.Data.PNat.Defs
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.RingTheory.Polynomial.Wronskian
import MathlibExt.Algebra.Polynomial.Wronskian

/-!
# Normalized Hermite remainder for two equal rows
-/

open Polynomial

namespace MetaMathlibExt

/-- **Normalized equal-row Hermite remainder.** For a positive integer $n$, the remainder
$R_{(n,n)}$ for the partition $(n,n)$ of $2n$ is a polynomial in $\mathbb Z[x]$ with
$R_{(n,n)}(0) \ne 0$. In the original variable $x$, with Vandermonde factor $1$ and no power
of $x$ removed, it is the Wronskian determinant of the probabilists' Hermite polynomials
$\mathrm{He}_n,\mathrm{He}_{n+1}$, namely
$\mathrm{He}_n\mathrm{He}'_{n+1}-\mathrm{He}'_n\mathrm{He}_{n+1}$ with formal derivatives.

Source: [Codruţ Grosu and Corina Grosu, *The irreducibility of some Wronskian Hermite polynomials*,
Indagationes Mathematicae (N.S.) 32 (2021), 456–497 (arXiv:2007.00065v1, Definition 1 and
remainder convention, p. 2; §6, proofs of Lemmas 34 and 37, pp. 19 and 21)][grosu2021wronskian]
(not read; unverified). -/
public def_wanted equalRowHermiteRemainder (n : ℕ+) :
    {R : ℤ[X] // R = polynomialWronskian ![hermite n, hermite ((n : ℕ) + 1)] ∧
      R = wronskian (hermite n) (hermite ((n : ℕ) + 1)) ∧ R.eval 0 ≠ 0}

end MetaMathlibExt
