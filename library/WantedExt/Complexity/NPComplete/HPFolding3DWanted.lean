/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PROTEIN FOLDING IN THE 3D HP MODEL is NP-complete

Source:
B. Berger and T. Leighton, "Protein folding in the hydrophobic-hydrophilic (HP) model is
NP-complete", Journal of Computational Biology 5 (1998), 27-40, doi:10.1089/cmb.1998.5.27.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.HPFoldingWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D

/-!
# PROTEIN FOLDING IN THE 3D HP MODEL is NP-complete

INSTANCE: a string `s` over `{H, P}` and an integer `K`. QUESTION: is there a folding of `s` in
the cubic lattice `ℤ³` (a self-avoiding walk: a one-to-one map of the residues to lattice points
sending consecutive residues to adjacent points) with at least `K` H-H contacts (pairs of `H`
residues not consecutive in `s` that are mapped to adjacent lattice points)?

This is PROTEIN FOLDING IN THE HP MODEL (`HPFoldingWanted`, which states the square-lattice
case) on the cubic lattice: the instance type `HPFolding.HPFoldingInstance`, the foldings
`HPFolding.IsFolding`, the contacts `HPFolding.contacts` and the decision problem
`HPFolding.hpFoldingDec` are reused with dimension `3`, i.e., on MathlibExt's
`StatMech.Lattice.hypercubicLattice 3`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings are no-instances.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `HPFolding.hpFoldingDec 3` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `HPFolding.hpFoldingDec 3` from SAT (`Cslib.CookLevin.satDec`), which is already proved
NP-complete. `Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the
reduction into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.
-/

/-- **PROTEIN FOLDING IN THE 3D HP MODEL belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem_wanted hpFolding3D_mem_NP :
    HPFolding.hpFoldingDec 3 ∈ Cslib.Complexity.NP

/-- **SAT reduces to PROTEIN FOLDING IN THE 3D HP MODEL.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Berger and Leighton (1998). -/
public theorem_wanted satDec_polyManyOneRed_hpFolding3D :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (HPFolding.hpFoldingDec 3)

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D
