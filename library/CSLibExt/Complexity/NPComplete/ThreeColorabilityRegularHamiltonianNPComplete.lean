/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianMemNP
import CSLibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonianSatDecPolyManyOneRedThreeColorabilityRegularHamiltonian
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-COLORABILITY OF k-REGULAR HAMILTONIAN GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian

/-- **3-COLORABILITY OF `k`-REGULAR HAMILTONIAN GRAPHS is NP-complete.** For every natural number
`k ≥ 4`, this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a simple graph on the vertices
`0, …, n - 1`, given by `n` and an edge list without loops or repeated edges, that is `k`-regular
and has a Hamiltonian cycle, together with the number `3` of colors, and the question is whether the
vertices can be colored with three colors so that adjacent vertices receive different colors; the
Hamiltonian cycle is not part of the instance, and bitstrings that encode no such instance are
rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent problem);
H. Fleischner and G. Sabidussi, "3-colorability of 4-regular Hamiltonian graphs", Journal of Graph
Theory 42(2) (2003), 125-140, doi:10.1002/jgt.10079 (the case `k = 4`); D. Cavallaro, *Hamiltonicity
and the computational complexity of graph problems*, Bachelor thesis, Technische Universität Berlin
(2019), Theorem 4.9 (the case `k = 4`, attributed to Fleischner and Sabidussi) and Theorem 4.10
(every fixed `k ≥ 4`); ISGCI, *Information System on Graph Classes and their Inclusions*, classes
4-regular ∩ hamiltonian (gc_1318) and 5-regular ∩ hamiltonian (gc_1317), problem 3-Colourability:
NP-complete. -/
public theorem threeColorabilityRegularHamiltonian_npComplete (k : ℕ) (hk : 4 ≤ k) :
    Cslib.Complexity.NPComplete (threeColorabilityRegularHamiltonianDec k) :=
  Cslib.Complexity.NPComplete.mk (threeColorabilityRegularHamiltonian_mem_NP k hk)
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_threeColorabilityRegularHamiltonian k hk))

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityRegularHamiltonian
