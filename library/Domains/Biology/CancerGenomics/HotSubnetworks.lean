/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.InsulatedHeatDiffusion
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.Matrix.Diagonal

/-!
# Exchanged heat and hot subnetworks

HotNet2's exchanged heat matrix, threshold digraph, and strongly connected hot subnetworks.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.HotSubnetworksWanted

/-- The exchanged heat matrix `E = F D_h`, where `F = G.insulatedHeatDiffusionMatrix β` is the
insulated heat diffusion matrix of the interaction graph `G` with parameter `β`, and
`D_h = Matrix.diagonal h` is the diagonal matrix of the gene scores `h`; entrywise,
`E i j = F i j * h j`.

Source: Leiserson et al., *Nature Genetics* 47 (2015), Online Methods,
"Exchanged heat matrix", https://doi.org/10.1038/ng.3168. -/
def exchangedHeatMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (h : V → ℝ) : Matrix V V ℝ :=
  G.insulatedHeatDiffusionMatrix β * Matrix.diagonal h

/-- The threshold digraph has an arrow `j → i` exactly when `δ < E i j`, with weight
`E i j` supplied by `exchangedHeatMatrix`.

Source: Leiserson et al., *Nature Genetics* 47 (2015), Online Methods,
"Identification of hot subnetworks", https://doi.org/10.1038/ng.3168. -/
@[instance_reducible]
def hotQuiver {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (h : V → ℝ) (δ : ℝ) : Quiver V where
  Hom j i := PLift (δ < exchangedHeatMatrix G β h i j)

-- Keep the model's hypotheses as stated, although the component construction does not need them.
set_option linter.unusedVariables false in
/-- **Exchanged heat and hot subnetworks.** For a finite interaction graph in which every
gene has at least one interaction, an insulating parameter `0 < β ≤ 1`, nonnegative gene
scores `h`, and a threshold `δ > 0`, form the exchanged heat matrix and its threshold digraph.
The returned family consists exactly of its strongly connected components: nonempty fibers
of `Quiver.StronglyConnectedComponent.mk`, equivalently maximal sets of genes with mutual
directed-path reachability. Directed paths may have length zero.

Source: M. D. M. Leiserson, F. Vandin, H.-T. Wu, J. R. Dobson, J. V. Eldridge, et al.,
"Pan-cancer network analysis identifies combinations of rare somatic mutations across
pathways and protein complexes", *Nature Genetics* 47 (2015), 106–114, Online Methods,
"Exchanged heat matrix" and "Identification of hot subnetworks",
https://doi.org/10.1038/ng.3168. -/
def hotSubnetworks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, 0 < G.degree v)
    (β : ℝ) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) (h : V → ℝ) (hh : ∀ i, 0 ≤ h i)
    (δ : ℝ) (hδ : 0 < δ) :
    { result : Set (Set V) //
      letI := hotQuiver G β h δ
      ∀ C : Set V, C ∈ result ↔ C.Nonempty ∧
        ∃ s : Quiver.StronglyConnectedComponent V,
          C = { v | Quiver.StronglyConnectedComponent.mk v = s } } := by
  letI := hotQuiver G β h δ
  refine ⟨Set.range (fun s : Quiver.StronglyConnectedComponent V ↦
    {v | Quiver.StronglyConnectedComponent.mk v = s}), ?_⟩
  intro C
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨v, hv⟩ := Quotient.exists_rep s
    exact ⟨⟨v, hv⟩, s, rfl⟩
  · rintro ⟨_, s, rfl⟩
    exact ⟨s, rfl⟩

end WantedExt.Biology.HotSubnetworksWanted
