/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.SingleCut
public import Mathlib.Computability.Partrec
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Parameterized counting of shortest single cut-and-join scenarios

The two parameters are intrinsic to the same encoded pair of genomes. The time bound uses
computable unary padding as in `MetaMathlibExt.Complexity.KeyTheorems.Parameterized.FPTTime`.
-/

namespace Cslib.Bioinformatics.Rearrangement.SingleCut

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- **Fixed-parameter tractability of Pairwise Rearrangement.** Count the shortest sequences
of cuts, joins and cut-joins from the first genome to the second, counting each sequence of
successive states once. The number of nontrivial adjacency-graph components is at most the
SCaJ distance. The count is fixed-parameter tractable in each of these two parameters.

The adjacency graph has one edge per extremity. Its components are represented by components
of the union of the two matchings on extremities. Count each component containing an
extremity with different neighbour sets in the two matchings, excluding shared adjacencies
and shared telomeres.

The input `x` encodes a unary gene count and two adjacency lists with binary endpoints, as
in `decodeGenomes`. For each parameter there are a computable function `f` and a polynomial-time
map `A` such that on `x` padded with `f k` true bits in a separate field, where `k` is the
parameter of `x`, `A` returns the exact binary count, least significant bit first. Zero is the
empty word. Invalid encodings and lists of length other than two have parameter and count zero.
Identical genomes have count one, even on zero genes.

Source: [L. Bailey et al., *Pairwise Rearrangement is Fixed-Parameter Tractable in the
Single Cut-and-Join Model*
(§2, Theorem 1.1 and Corollary 1.2) (not read; unverified)][bailey2024pairwise]. -/
public theorem_wanted pairwiseRearrangement_fpt :
    let nontrivialComponents (n : ℕ) (G H : Genome n) :=
      Set.ncard ((G.val ⊔ H.val).connectedComponentMk ''
        {v | G.val.neighborSet v ≠ H.val.neighborSet v})
    let tractable (parameter : (n : ℕ) → Genome n → Genome n → ℕ) : Prop :=
      ∃ f : ℕ → ℕ, Computable f ∧ ∃ A : List Bool × List Bool → List Bool, IsPolyTime A ∧
        ∀ x : List Bool,
          let k := match decodeGenomes x with
            | some ⟨n, [G, H]⟩ => parameter n G H
            | _ => 0
          A (x, List.replicate (f k) true) = bitEncode (pairwiseRearrangement x)
    (∀ (n : ℕ) (G H : Genome n), nontrivialComponents n G H ≤ (scaj n).dist G H) ∧
      tractable nontrivialComponents ∧ tractable (fun n G H => (scaj n).dist G H)

end Cslib.Bioinformatics.Rearrangement.SingleCut
