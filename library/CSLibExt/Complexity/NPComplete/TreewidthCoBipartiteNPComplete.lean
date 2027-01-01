/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteHardness
import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TREEWIDTH ON CO-BIPARTITE GRAPHS is NP-complete

## References

- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
  SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024.
- H. L. Bodlaender, É. Bonnet, L. Jaffke, D. Knop, P. T. Lima, M. Milanič, S. Ordyniak, S.
  Pandey and O. Suchý, "Treewidth is NP-complete on cubic graphs", Electronic Journal of
  Combinatorics 32(3) (2025), #P3.36, doi:10.37236/13205 (arXiv:2301.10031, "Treewidth is
  NP-complete on cubic graphs (and related results)": Section 2, Corollary 3.2 and the
  introduction).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite

/-- **TREEWIDTH ON CO-BIPARTITE GRAPHS is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem treewidthCoBipartite_npComplete :
    Cslib.Complexity.NPComplete treewidthCoBipartiteDec :=
  Cslib.Complexity.NPComplete.mk treewidthCoBipartite_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_treewidthCoBipartite)

end MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
