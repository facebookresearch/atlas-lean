/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KFlowAndCompression
public import Domains.Biology.ComputationalBiology.KFlowAndCompression.Words

/-!
# The kernel lower bound for k-Flow Decomposition

The masked compression comes from serial layers sharing one weight list. The certificate
for a negative input uses the short answers, not a decision procedure for them.
-/

namespace WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

open Domains.Biology.ComputationalBiology.FlowDecomposition

/-- **No polynomial kernel for k-Flow Decomposition unless NP ⊆ coNP/poly.** If the k-Flow
Decomposition problem `kfdParam`, parameterized by the number `k` of paths, has a polynomial
kernel, then NP ⊆ coNP/poly.

Source: K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript
assembly*, arXiv:1706.07851 (2017), Theorem 14, by an AND-cross-composition and the source's
Proposition 13, quoting H. L. Bodlaender, B. M. P. Jansen and S. Kratsch,
*Kernelization lower bounds by cross-composition*, SIAM J. Discrete Math. 28 (2014), 277–305. -/
public theorem np_subset_coNPPoly_of_hasPolyKernel_kfdParam :
    HasPolyKernel kfdParam → Cslib.Complexity.NP ⊆ coNPPoly := by
  intro hk L hL
  exact Cslib.Complexity.AndCompression.mem_coNPPoly (Kernel.compress hk L hL)

end WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
