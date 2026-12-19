/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MinimumFragmentRemovalDefs

/-!
# MINIMUM SNP REMOVAL: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.MinimumSnpRemovalWanted` use, moved here unchanged so that their
proofs can import them from `CSLibExt`.

INSTANCE: an SNP matrix `M`, an `n × m` matrix over `{A, B, -}` whose rows are fragments and
whose columns are SNPs, and an integer `K`.
QUESTION: can at most `K` SNPs (columns) be removed so that the resulting matrix is feasible?

The definitions are those of Lancia, Bafna, Istrail, Lippert and Schwartz (Section 1.3, pp.
184-185), as in `MinimumFragmentRemovalDefs`: a matrix is feasible if its fragment conflict graph
`G_F` is bipartite; MSR asks to remove the minimum number of snips (columns) so that the resulting
matrix is feasible. (The source calls the problem Minimum Snip Removal, using snip for an SNP;
later literature writes Minimum SNP Removal.) Theorem 8 (p. 193) proves MSR NP-hard, already for
matrices with at most two gaps per fragment.

The instance, its well-formedness and the conflict graph are those of `MinimumFragmentRemovalDefs`
(entries `0` for `A`, `1` for `B`, `2` for a hole). A column is removed by replacing its entries
with holes, matching the source's treatment of deletion in the proof of Theorem 3 (p. 187): the
conflicts of the resulting matrix are exactly the conflicts at the remaining columns. `K` uses
the canonical binary encoding.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

## References

* [G. Lancia, V. Bafna, S. Istrail, R. Lippert, and R. Schwartz, *SNPs Problems, Complexity, and
  Algorithms* (Section 1.3, pp. 184-185; Theorem 3, p. 187; Theorem 8, p. 193)][lancia2001snps]
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval

open MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open MinimumFragmentRemoval (fragmentConflictGraph)

/-- The matrix with the columns in `C` removed: their entries are replaced by holes (`2`). -/
def removeColumns (i : MinimumErrorCorrectionInstance) (C : Finset (Fin i.1)) :
    MinimumErrorCorrectionInstance :=
  (i.1, i.2.1.map (fun X => X.mapIdx fun k x => if k ∈ C.map Fin.valEmbedding then 2 else x),
    i.2.2)

/-- Well-formedness of an instance: every row has length `m` and entries in `{0, 1, 2}` (that of
MINIMUM FRAGMENT REMOVAL). -/
def WellFormed (i : MinimumErrorCorrectionInstance) : Prop :=
  MinimumFragmentRemoval.WellFormed i

/-- Removing some set `C` of at most `K` columns leaves a feasible matrix: its fragment conflict
graph is bipartite. -/
def MinimumSnpRemovalFeasible (i : MinimumErrorCorrectionInstance) : Prop :=
  ∃ C : Finset (Fin i.1), C.card ≤ i.2.2 ∧ (fragmentConflictGraph (removeColumns i C)).IsBipartite

open Classical in
/-- MINIMUM SNP REMOVAL as a decision problem over bitstrings. -/
noncomputable def minimumSnpRemovalDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumErrorCorrectionInstance) x with
  | some i => decide (WellFormed i ∧ MinimumSnpRemovalFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MinimumSnpRemoval
