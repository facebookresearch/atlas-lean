/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.Phylogenetics.Binets
public import MathlibExt.Computability.SemialgebraicInstance

/-!
# Binet compatibility and optimization

Both decision problems take the union of the leaf pairs as the ambient label set. They use
the repository's bitstring encodings of lists and pairs, binary natural numbers and signed
integers. The small-set conventions in `Compatible` make singleton splits explicit and
extend the threshold question to an empty input list.

## References

* [L. van Iersel, V. Moulton, E. de Swart and T. Wu, *Binets: fundamental building blocks for
  phylogenetic networks* (§§2.3, 4, 6–7)][vanIerselEtAl2017Binets].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.Binets

open MetaMathlibExt.BitstringEncoding (bitEncode)
open Cslib.Complexity (DecisionProblem)

/-- Simultaneous display by one network of class `P` on `X`. With fewer than two labels
we take precisely the empty collection to be compatible: a singleton side in the recursion
represents one leaf, and the empty input to the threshold problem has score zero.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§4, compatibility and Theorem 2)][vanIerselEtAl2017Binets]. -/
def Compatible (P : Finset ℕ → Arcs → Prop) (X : Finset ℕ) (B : Finset Binet) : Prop :=
  if X.card ≤ 1 then B = ∅ else ∃ E, P X E ∧ ∀ b ∈ B, Displays E (shape b)

open Classical in
/-- Number of distinct members of the input displayed by `E`. -/
noncomputable def score (B : Finset Binet) (E : Arcs) : ℕ :=
  (B.filter fun b => Displays E (shape b)).card

/-- A binary level-1 network on the combined leaf set with maximum display score. -/
def Optimal (B : Finset Binet) (E : Arcs) : Prop :=
  LevelOneOn (leafSet B) E ∧ ∀ F, LevelOneOn (leafSet B) F → score B F ≤ score B E

/-! ## Decision problems -/

open Classical in
/-- Compatibility of a thin set of arbitrary binets. Input is an encoded nonempty list of
arc lists with no repeated arcs or repeated leaf pairs. Each list presents a recoverable
two-leaf network, and a single recoverable network on the combined labels must display them
all. Neither the input nor the witness must be binary. Other strings are rejected.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§6, Theorem 5)][vanIerselEtAl2017Binets]. The serialization is specified here. -/
noncomputable def thinBC : DecisionProblem := fun w =>
  decide (∃ L : List (List (ℕ × ℕ)), w = bitEncode L ∧ L ≠ [] ∧
    (L.map fun l => taxa l.toFinset).Nodup ∧
    (∀ l ∈ L, l.Nodup ∧ (taxa l.toFinset).card = 2 ∧ NetworkOn (taxa l.toFinset) l.toFinset) ∧
    ∃ E, NetworkOn (L.toFinset.biUnion fun l => taxa l.toFinset) E ∧
      ∀ l ∈ L, Displays E l.toFinset)

/-- Some subset of size at least `k` is displayed by a network of class `P` on the full
combined leaf set. The comparison uses integers, including nonpositive thresholds. -/
def Meets (P : Finset ℕ → Arcs → Prop) (B : Finset Binet) (k : ℤ) : Prop :=
  ∃ S ⊆ B, k ≤ (S.card : ℤ) ∧ Compatible P (leafSet B) S

open Classical in
/-- Maximum Binet Compatibility: the input encodes a duplicate-free list of valid binary
level-1 binet codes and an integer threshold. When `denseOnly` is true the set must also be
dense. Accept if a binary network meets the threshold. Other strings are rejected.

Source: [van Iersel et al., *Binets: fundamental building blocks for phylogenetic networks*
(§7, MBC and Theorem 6)][vanIerselEtAl2017Binets]. The serialization is specified here. -/
noncomputable def mbc (denseOnly : Bool) : DecisionProblem := fun w =>
  decide (∃ (L : List Binet) (k : ℤ), w = bitEncode (L, k) ∧ L.Nodup ∧ Valid L.toFinset ∧
    (denseOnly = true → Dense L.toFinset) ∧ Meets BinaryOn L.toFinset k)

end Domains.Biology.Phylogenetics.Binets
