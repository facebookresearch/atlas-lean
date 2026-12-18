/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# CONSECUTIVE ONES MATRIX PARTITION is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR15] CONSECUTIVE ONES MATRIX PARTITION
(attributed to W. Lipski, Jr. [1978], private communication).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationWanted

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition

/-!
# CONSECUTIVE ONES MATRIX PARTITION is NP-complete

INSTANCE: an `m × n` matrix `A` of `0`'s and `1`'s. QUESTION: can the rows of `A` be partitioned
into two groups such that the resulting `m₁ × n` and `m₂ × n` matrices (`m₁ + m₂ = m`) each have
the consecutive ones property?

This is Garey and Johnson's [SR15] (p. 229), with reference "[Lipsky, 1978]" (their spelling of
W. Lipski, Jr.; a private communication per their bibliography), transformation from
HAMILTONIAN PATH for cubic graphs; the original was not available. Membership in NP: the
partition and a column permutation for each group are a certificate.

The matrix is a list of `m` rows, each a list of `n` Booleans (`true` for `1`); rows and columns
are indexed from `0`. The partition is a map `g` from rows to `Bool`: one group is the rows with
`g r = true`, the other the rest (`m₁ + m₂ = m`; a group may be empty). The consecutive ones
property is `ConsecutiveOnesMatrixAugmentation.HasConsecutiveOnes`: some permutation of the
columns makes the `1`'s of every row consecutive. It is applied to `A` with the rows outside the
group replaced by rows of `0`'s; a row of `0`'s constrains no column order, so this says exactly
that the matrix formed by the rows of the group has the property.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module states the two halves of NP-completeness described in `WantedExt/README.md`: membership
in `Cslib.Complexity.NP`, and a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`).
-/

/-- An instance: the number of columns `n` and the rows of `A` (each a list of `n` entries,
`true` for `1`). -/
abbrev ConsecutiveOnesMatrixPartitionInstance := ℕ × List (List Bool)

/-- Well-formedness of an instance: every row has exactly `n` entries. -/
def WellFormed (i : ConsecutiveOnesMatrixPartitionInstance) : Prop :=
  ∀ row ∈ i.2, row.length = i.1

/-- The entry `a_rc` of `A` in row `r` and column `c` (indices from `0`). -/
def entry (i : ConsecutiveOnesMatrixPartitionInstance) (r : Fin i.2.length) (c : Fin i.1) :
    Bool :=
  (i.2.get r).getD c false

/-- The rows can be split into the group `g r = true` and the group `g r = false` so that the
matrix of each group has the consecutive ones property. -/
def ConsecutiveOnesMatrixPartitionFeasible (i : ConsecutiveOnesMatrixPartitionInstance) :
    Prop :=
  ∃ g : Fin i.2.length → Bool,
    ConsecutiveOnesMatrixAugmentation.HasConsecutiveOnes (fun r c => g r && entry i r c) ∧
      ConsecutiveOnesMatrixAugmentation.HasConsecutiveOnes (fun r c => !g r && entry i r c)

open Classical in
/-- CONSECUTIVE ONES MATRIX PARTITION as a decision problem over bitstrings. -/
noncomputable def consecutiveOnesMatrixPartitionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConsecutiveOnesMatrixPartitionInstance) x with
  | some i => decide (WellFormed i ∧ ConsecutiveOnesMatrixPartitionFeasible i)
  | none => false

/-- **CONSECUTIVE ONES MATRIX PARTITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted consecutiveOnesMatrixPartition_mem_NP :
    consecutiveOnesMatrixPartitionDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to CONSECUTIVE ONES MATRIX PARTITION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Lipski, "Generalizations of the consecutive ones property and
related NP-complete problems", Coordinated Science Laboratory Report T-67, University of Illinois at
Urbana-Champaign (1978), Theorem 1 (Problem 6: partitioning a family of sets into two linear
families, i.e. families whose incidence matrix has the consecutive ones property) (unrefereed
technical report). -/
public theorem_wanted satDec_polyManyOneRed_consecutiveOnesMatrixPartition :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveOnesMatrixPartitionDec

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition
