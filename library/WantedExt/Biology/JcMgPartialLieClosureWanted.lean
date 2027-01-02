/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CodonOmega
public import Domains.Biology.Phylogenetics.JcMgPartialLieClosure
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace WantedExt.Biology.JcMgPartialLieClosureWanted

open MathlibExt.Biology.Phylogenetics.CodonModel
open MathlibExt.Biology.Phylogenetics.JukesCantor
open Domains.Biology.Phylogenetics.JcMgPartialLieClosure
open scoped BigOperators

/-- **Non-stochastic directions in partial Lie closures of JC-MG.** Let $P_k$ be the
partial Lie closure through generation $k$, counting each bracket expression by its
number of brackets plus one. Suppose $1\leq k\leq 10$, the linear closure $P_1$ is
strictly contained in $P_k$, and $\dim_{\mathbb R}(P_k)<227$. Every matrix
$Q\in P_k\setminus P_1$ has an entry $Q_{ij}<0$ for some $i\ne j$. Thus no matrix
added beyond the linear closure is a stochastic rate matrix.

Source: Julia A. Shore, Jeremy G. Sumner, and Barbara R. Holland,
*The impracticalities of multiplicatively-closed codon models: a retreat to linear
alternatives*, Journal of Mathematical Biology 81 (2020), 549–573,
doi:10.1007/s00285-020-01519-5. -/
theorem_wanted exists_neg_offDiag_of_mem_jcMgPartialLieClosure
    (k : ℕ) (_hk : 1 ≤ k ∧ k ≤ 10)
    (_hproper : jcMgPartialLieClosure 1 < jcMgPartialLieClosure k)
    (_hdim : Module.finrank ℝ (jcMgPartialLieClosure k) < 227)
    (Q : Matrix Codon Codon ℝ) (_hQ : Q ∈ jcMgPartialLieClosure k)
    (_hnew : Q ∉ jcMgPartialLieClosure 1) :
    ∃ i j : Codon, i ≠ j ∧ Q i j < 0

end WantedExt.Biology.JcMgPartialLieClosureWanted
