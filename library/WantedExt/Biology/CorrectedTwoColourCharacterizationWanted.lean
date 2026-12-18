/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.Phylogenetics.AhoTreeCharacterization

/-! # The corrected two-colour characterization of best match graphs -/

@[expose] public section

namespace WantedExt.Biology.CorrectedTwoColourCharacterizationWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.AhoTreeCharacterizationWanted

/-- The vertices whose colours are `s` or `t`. -/
abbrev TwoColourVertices {α : Type*} {n : ℕ} (σ : α → Fin n) (s t : Fin n) :=
  {x : α // σ x = s ∨ σ x = t}

/-- The induced digraph on the two selected colours. Its colouring is the restriction of `σ`. -/
def twoColourGraph {α : Type*} {n : ℕ} (G : Digraph α) (σ : α → Fin n)
    (s t : Fin n) : Digraph (TwoColourVertices σ s t) where
  Adj x y := G.Adj x.val y.val

/-- Every induced graph on distinct colours is a best match graph. Sink-freeness (N4)
is included explicitly.
Surjectivity of the ambient colouring ensures that both selected colours occur. -/
def PairwiseBestMatchGraphs {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (G : Digraph α) (σ : α → Fin n) : Prop :=
  ∀ s t : Fin n, s ≠ t →
    (∀ x : TwoColourVertices σ s t, ∃ y : TwoColourVertices σ s t, G.Adj x.val y.val) ∧
    IsBestMatchGraph (twoColourGraph G σ s t) (fun x => σ x.val)

/-- The union of all nondegenerate triples displayed by the least resolved trees of the
two-colour induced best match graphs, transported to the full vertex type. Quantifying over
least resolved explaining trees avoids choosing a tree when no such tree exists. -/
def pairwiseLeastResolvedTriples {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (G : Digraph α) (σ : α → Fin n) : Set (Triplet α) :=
  {r | r.x ≠ r.y ∧ r.x ≠ r.z ∧ r.y ≠ r.z ∧
    ∃ s t : Fin n, s ≠ t ∧
      ∃ H : Finset (Finset (TwoColourVertices σ s t)),
        LeastResolved H (twoColourGraph G σ s t) (fun x => σ x.val) ∧
        ∃ u : Triplet (TwoColourVertices σ s t),
          DisplaysTriplet H u ∧ r = ⟨u.x.val, u.y.val, u.z.val⟩}

/-- A triple set is consistent when some rooted phylogenetic tree on the full leaf set
displays every triple in it. -/
def TriplesConsistent {α : Type*} [Fintype α] [DecidableEq α]
    (R : Set (Triplet α)) : Prop :=
  ∃ H : Finset (Finset α), IsHierarchy Finset.univ H ∧ ∀ r ∈ R, DisplaysTriplet H r

/-- A connected finite nonempty vertex-coloured digraph with exactly `n` used colours is an
`n`-coloured best match graph if and only if every two-colour induced digraph is a two-coloured
best match graph, the union of all triples displayed by their least resolved trees is
consistent, and the Aho tree of that union reconstructs exactly the original digraph.
In that case this Aho tree is the unique least resolved explaining tree, up to root- and
leaf-label-preserving isomorphism, represented here by equality of cluster systems.

For every best match graph, the Aho trees of its informative triples and of its pairwise
least resolved triple union both exist and have the same cluster system. For a properly
coloured digraph whose two-colour induced digraphs are best match graphs, consistency of
either triple set ensures that its Aho tree exists and its best match graph has only arcs
of the original digraph. These supporting conclusions do not require connectedness.

Connectedness means connectedness after forgetting arc orientations. Finiteness, nonemptiness
and surjective colouring make explicit the source's finite leaf-coloured tree setting.
The inherited `ahoTree` runs BUILD on the full vertex set, including leaves absent from the
triples. The pairwise condition explicitly includes sink-freeness (N4).

Source: D. Schaller et al., "Corrigendum to 'Best match graphs'", Journal of Mathematical
Biology 82 (2021), 47, corrected Theorem 9, property (N4), and Propositions 2 and 3,
https://doi.org/10.1007/s00285-021-01601-6. See also M. Geiß et al., "Best match graphs",
Journal of Mathematical Biology 78 (2019), 2015–2057, Theorem 9 as corrected,
https://doi.org/10.1007/s00285-019-01332-9. -/
public theorem_wanted isBestMatchGraph_iff_twoColour_ahoTree_explains
    (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) (G : Digraph α) (σ : α → Fin n) (hσ : Function.Surjective σ) :
    (∀ hconnected : (SimpleGraph.fromRel G.Adj).Connected,
      (IsBestMatchGraph G σ ↔
        PairwiseBestMatchGraphs G σ ∧
        TriplesConsistent (pairwiseLeastResolvedTriples G σ) ∧
        ∃ H : Finset (Finset α),
          ahoTree (pairwiseLeastResolvedTriples G σ) = some H ∧ bestMatchGraph H σ = G) ∧
      (IsBestMatchGraph G σ →
        ∃ H : Finset (Finset α), ahoTree (pairwiseLeastResolvedTriples G σ) = some H ∧
          LeastResolved H G σ ∧
          ∀ H' : Finset (Finset α), LeastResolved H' G σ → H' = H)) ∧
    (IsBestMatchGraph G σ →
      ∃ H : Finset (Finset α), ahoTree (informativeTriples G σ) = some H ∧
        ahoTree (pairwiseLeastResolvedTriples G σ) = some H) ∧
    (∀ hproper : ∀ x y : α, G.Adj x y → σ x ≠ σ y,
      PairwiseBestMatchGraphs G σ → TriplesConsistent (informativeTriples G σ) →
        ∃ H : Finset (Finset α), ahoTree (informativeTriples G σ) = some H ∧
          ∀ x y : α, (bestMatchGraph H σ).Adj x y → G.Adj x y) ∧
    (∀ hproper : ∀ x y : α, G.Adj x y → σ x ≠ σ y,
      PairwiseBestMatchGraphs G σ → TriplesConsistent (pairwiseLeastResolvedTriples G σ) →
        ∃ H : Finset (Finset α), ahoTree (pairwiseLeastResolvedTriples G σ) = some H ∧
          ∀ x y : α, (bestMatchGraph H σ).Adj x y → G.Adj x y)

end WantedExt.Biology.CorrectedTwoColourCharacterizationWanted
