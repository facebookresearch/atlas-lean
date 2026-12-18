/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LongestRunSubsequenceKernelMachine

/-!
# Polynomial-time computability of the run-subsequence kernel

`isPolyTime_lrsKernel`: the kernelization map `lrsKernel` on pairs `(S, k)` with `S : List ℕ` is
polynomial-time computable. The multi-stack machine of
`Domains.Biology.ComputationalBiology.LongestRunSubsequenceKernelMachine` computes the raw map
`LongestRunSubsequenceKernel.kernelRaw` in polynomial time
(`LongestRunSubsequenceKernel.isPolyTime_kernelRaw`), and on encodings `kernelRaw` agrees with
`lrsKernel` (`LongestRunSubsequenceKernel.kernelRaw_bitEncode`).

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14
(arXiv:2011.08119v2), Section 2, Parameterized Complexity and Observation 6 with its proof.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted

open Cslib.Bioinformatics.LongestRunSubsequence
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Domains.Biology.ComputationalBiology.LongestRunSubsequenceKernel

/-- **Polynomial-time computability of the run-subsequence kernel.** The map that sends a pair
`(S, k)` of a string `S : List ℕ` and a number `k : ℕ` to `lrsKernel S k` is polynomial-time
computable with respect to the canonical bitstring encodings (`IsPolyTime`). This is the
running-time part of the definition of a kernel; the equivalence of the instances and the
bounds `S'.length ≤ k ^ 2` and `k' ≤ k` on `(S', k') = lrsKernel S k` are `lrsKernel_spec`.

Source: R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity
results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14
(arXiv:2011.08119v2), Section 2, Parameterized Complexity (a kernel is a polynomial-time
computable function) and Observation 6 with its proof. -/
theorem isPolyTime_lrsKernel :
    IsPolyTime (fun p : List ℕ × ℕ => lrsKernel p.1 p.2) :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyEncoded isPolyTime_kernelRaw
    (fun p => kernelRaw_bitEncode p.1 p.2)

end WantedExt.Biology.ComputationalBiology.LongestRunSubsequenceWanted
