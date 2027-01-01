/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityHardness
import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TREEWIDTH ON COCOMPARABILITY GRAPHS is NP-complete

## References

- H. L. Bodlaender, "A tourist guide through treewidth", Acta Cybernetica 11 (1993), 1-21 (Table
  1: TREEWIDTH is NP-complete on cocomparability graphs, citing Arnborg, Corneil and
  Proskurowski and Habib and Möhring).
- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
  SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024.
- M. Habib and R. H. Möhring, "Treewidth of cocomparability graphs and a new order-theoretic
  parameter", Order 11 (1994), 47-60, doi:10.1007/BF01462229.
- H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S.
  Pandey and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of
  Combinatorics 32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, Corollary 3.2,
  attributed in Section 1 to Arnborg, Corneil and Proskurowski).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability

/-- **TREEWIDTH ON COCOMPARABILITY GRAPHS is NP-complete.** The decision problem belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem treewidthCocomparability_npComplete :
    Cslib.Complexity.NPComplete treewidthCocomparabilityDec :=
  Cslib.Complexity.NPComplete.mk treewidthCocomparability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_treewidthCocomparability)

end MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability
