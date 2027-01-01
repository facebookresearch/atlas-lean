/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthHamiltonianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthHamiltonianHardness
import CSLibExt.Complexity.NPComplete.TreewidthHamiltonianMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TREEWIDTH ON HAMILTONIAN GRAPHS is NP-complete

## References

- D. Cavallaro, *Hamiltonicity and the computational complexity of graph problems*, Bachelor
  thesis, Technische Universität Berlin (2019), Theorem 7.3.
- S. Arnborg, D. G. Corneil and A. Proskurowski, "Complexity of finding embeddings in a k-tree",
  SIAM Journal on Algebraic and Discrete Methods 8 (1987), 277-284, doi:10.1137/0608024 (the
  parent problem).
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "hamiltonian"
  (gc_1092), problem treewidth: NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian

/-- **TREEWIDTH ON HAMILTONIAN GRAPHS is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem treewidthHamiltonian_npComplete :
    Cslib.Complexity.NPComplete treewidthHamiltonianDec :=
  Cslib.Complexity.NPComplete.mk treewidthHamiltonian_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_treewidthHamiltonian)

end MetaMathlibExt.Complexity.NPComplete.TreewidthHamiltonian
