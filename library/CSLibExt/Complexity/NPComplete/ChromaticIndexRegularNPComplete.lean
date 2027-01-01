/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChromaticIndexRegular
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChromaticIndexRegularHardness

/-!
# CHROMATIC INDEX of `k`-regular graphs is NP-complete for every fixed `k ≥ 3`
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular

/-- **CHROMATIC INDEX of `k`-regular graphs is NP-complete for every fixed `k ≥ 3`.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), open problem [OPEN5] CHROMATIC INDEX. I. Holyer, "The
NP-completeness of edge-coloring", SIAM Journal on Computing 10(4) (1981), 718-720,
doi:10.1137/0210055 ($k = 3$). D. Leven and Z. Galil, "NP completeness of finding the chromatic
index of regular graphs", Journal of Algorithms 4(1) (1983), 35-44,
doi:10.1016/0196-6774(83)90032-9 ($k \ge 4$); restated as Theorem 2 of E. Galby, P. T. Lima, D.
Paulusma and B. Ries, "Classifying k-Edge Colouring for H-free graphs", Information Processing
Letters 146 (2019), 39-43, doi:10.1016/j.ipl.2019.02.006 (arXiv:1810.04379). -/
public theorem chromaticIndexRegular_npComplete (k : ℕ) (hk : 3 ≤ k) :
    Cslib.Complexity.NPComplete (chromaticIndexRegularDec k) :=
  Cslib.Complexity.NPComplete.mk (chromaticIndexRegular_mem_NP k hk)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_chromaticIndexRegular k hk))

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexRegular
