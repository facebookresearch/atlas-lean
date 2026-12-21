/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNLLN

/-!
# Structural indistinguishability of mass-action reaction networks

The target combines a criterion at each reactant complex with a decomposition into
inclusion-minimal pairs of reaction sets.
-/

public section

namespace WantedExt.Biology.IndistinguishableReactionNetworksWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNLLN (reactionVector)

/-- **Cone criterion and elementary decomposition.** Consider two finite sets of reactions
on the same finite species set. Each reaction is an ordered pair of natural-number complexes,
possibly equal. The sets are structurally indistinguishable if some strictly positive real
rates, chosen separately for each set, give identical mass-action vector fields on all real
states. The empty set gives the zero field.

Foo, Zanca, Flegg and Siekmann's claim is that this holds exactly when, at every complex,
the two cones intersect. Each cone consists of all sums of product-minus-reactant vectors
with strictly positive coefficients, using every reaction from that complex and no others;
with no such reactions the cone is the singleton zero. They also claim that every
indistinguishable pair is a finite componentwise union of elementary pairs, allowing the
empty union. Elementary pairs are minimal under componentwise inclusion among
indistinguishable pairs whose two sets are not both empty.

Source: [Y. S. Foo, A. Zanca, J. A. Flegg and I. Siekmann, *Quantifying network uncertainty
in chemical reaction network inference* (§3, Theorem 1; Supplementary §9,
Theorems 2–4)][foo2027network] (not read; unverified). -/
theorem_wanted cone_criterion_and_elementary_decomposition {S : Type*} [Fintype S]
    (G G' : Finset ((S → ℕ) × (S → ℕ))) :
    let ReactionSet := Finset ((S → ℕ) × (S → ℕ))
    let network (A : ReactionSet) : ReactionNetwork S A :=
      ⟨fun r => r.val.1, fun r => r.val.2⟩
    let indistinguishable (A B : ReactionSet) :=
      ∃ (k : A → ℝ) (k' : B → ℝ), (∀ r, 0 < k r) ∧ (∀ r, 0 < k' r) ∧
        (network A).massActionField k = (network B).massActionField k'
    let cone (A : ReactionSet) (y : S → ℕ) : Set (S → ℝ) :=
      let outgoing := A.filter fun r => r.1 = y
      {v | ∃ u : outgoing → ℝ, (∀ r, 0 < u r) ∧
        v = ∑ r, u r • reactionVector (network outgoing) r}
    let elementary := Minimal (fun p : ReactionSet × ReactionSet =>
      p ≠ (∅, ∅) ∧ indistinguishable p.1 p.2)
    (indistinguishable G G' ↔ ∀ y, (cone G y ∩ cone G' y).Nonempty) ∧
      (indistinguishable G G' → ∃ pairs : Finset (ReactionSet × ReactionSet),
        (∀ p ∈ pairs, elementary p) ∧ G = pairs.biUnion Prod.fst ∧ G' = pairs.biUnion Prod.snd)

end WantedExt.Biology.IndistinguishableReactionNetworksWanted
