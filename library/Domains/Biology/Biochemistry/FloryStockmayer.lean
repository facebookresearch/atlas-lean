/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Flory–Stockmayer branching-tree model

Under equal reactivity of unreacted functional groups and absence of intramolecular rings, this
mean-field model represents the potential bonds by a regular tree. The actual bonds are the open
edges of independent Bernoulli bond percolation. These definitions do not assert a gel point,
offspring distribution, or extinction theorem.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.FloryStockmayer

open MeasureTheory ProbabilityTheory

/-- A Flory–Stockmayer model has an infinite simple tree rooted at a branch unit, with each vertex
of degree `functionality ≥ 3` and with bond occupation probability `α ∈ [0, 1]`. The extended
cardinality equality requires the neighbor sets to be finite of exactly that degree.

Source: D. Das and A. A. Deniz, “Topological Considerations in Biomolecular Condensation”,
Biomolecules 13(1) (2023), 151, https://doi.org/10.3390/biom13010151, §2.2, the regular-tree
percolation model under the Flory–Stockmayer assumptions. -/
structure Model (V : Type*) where
  /-- Potential bonds between branch units. -/
  network : SimpleGraph V
  /-- The branch unit whose molecule is observed. -/
  root : V
  /-- Number of potential bonds at each vertex. -/
  functionality : ℕ
  /-- The branching functionality is at least three. -/
  functionality_ge_three : 3 ≤ functionality
  /-- The network is connected and has no cycles. -/
  tree : network.IsTree
  /-- The network has infinitely many vertices. -/
  infinite_vertices : Infinite V
  /-- Every vertex has the stated finite number of neighbors. -/
  regular : ∀ v, (network.neighborSet v).encard = functionality
  /-- Probability that each potential bond is open. -/
  α : unitInterval

namespace Model

variable {V : Type*} (m : Model V)

/-- The law of the open bond set. Each potential bond is independently open with probability
`m.α`; pairs not in the network's edge set do not represent potential bonds.

Source: Das and Deniz, Biomolecules 13(1) (2023), 151,
https://doi.org/10.3390/biom13010151, §2.2, bond percolation on the Bethe lattice. -/
noncomputable def bondLaw : Measure (Set (Sym2 V)) :=
  setBernoulli m.network.edgeSet m.α

/-- The molecule containing the root consists of all vertices connected to it by open potential
bonds, including the root itself. The set of open bonds need not contain every potential bond.

Source: Das and Deniz, Biomolecules 13(1) (2023), 151,
https://doi.org/10.3390/biom13010151, §2.2, the percolation interpretation of the polymer network.
-/
def rootMolecule (bonds : Set (Sym2 V)) : Set V :=
  {v | (m.network.deleteEdges bondsᶜ).Reachable m.root v}

/-- The open descendants of a neighbor consist of the vertices reachable from it by open bonds
without going through the original root. The bond from the root to the neighbor need not be open.

Source: A. Yadin, *Percolation*, §5.4, open clusters within the descendant subtrees,
https://www.math.bgu.ac.il/~yadina/teaching/percolation/percolation.pdf. -/
def openDescendants (bonds : Set (Sym2 V)) (x : m.network.neighborSet m.root) : Set V :=
  {v | ((m.network.deleteIncidenceSet m.root).deleteEdges bondsᶜ).Reachable x v}

/-- Level `n` in the potential subtree of `x` consists of vertices at graph distance `n` from
`x` after the root's incident bonds are removed. Extended graph distance excludes every other
component, whose distance is infinite.

Source: A. Yadin, *Percolation*, §5.4, Proposition 5.7 and the proof of Theorem 5.8,
https://www.math.bgu.ac.il/~yadina/teaching/percolation/percolation.pdf. -/
def generation (x : m.network.neighborSet m.root) (n : ℕ) : Set V :=
  {v | (m.network.deleteIncidenceSet m.root).edist x v = n}

private theorem finite_walk_endpoints {G : SimpleGraph V}
    (hG : ∀ u, (G.neighborSet u).Finite) (n : ℕ) (u : V) :
    {v : V | ∃ w : G.Walk u v, w.length = n}.Finite := by
  induction n generalizing u with
  | zero =>
    apply (Set.finite_singleton u).subset
    rintro v ⟨w, hw⟩
    cases w with
    | nil => exact Set.mem_singleton _
    | cons h w => simp at hw
  | succ n ih =>
    have h := (hG u).biUnion (t := fun w => {v : V | ∃ p : G.Walk w v, p.length = n})
      (fun w _ => ih w)
    apply h.subset
    rintro v ⟨w, hw⟩
    cases w with
    | nil => simp at hw
    | cons h p =>
      exact Set.mem_iUnion₂.mpr ⟨_, h, p, Nat.succ.inj hw⟩

/-- Each level `m.generation x n` of the potential descendant subtree of a neighbor `x` of the
root is a finite set of vertices.

Source: derived here. -/
theorem generation_finite (x : m.network.neighborSet m.root) (n : ℕ) :
    (m.generation x n).Finite := by
  have hlocal (v : V) : ((m.network.deleteIncidenceSet m.root).neighborSet v).Finite :=
    (Set.finite_of_encard_eq_coe (m.regular v)).subset
      (fun _ h => (SimpleGraph.deleteIncidenceSet_adj.mp h).1)
  exact (finite_walk_endpoints hlocal n (x : V)).subset fun _ hv =>
    SimpleGraph.exists_walk_of_edist_eq_coe hv

/-- The generation-`n` open descendant count is the size of the intersection of the open
cluster within the branch and level `n` of the potential subtree. This counts vertices, not
walks, and generation zero contains the branch's initial vertex.

Source: A. Yadin, *Percolation*, Proposition 5.7 and proof of Theorem 5.8,
https://www.math.bgu.ac.il/~yadina/teaching/percolation/percolation.pdf, level counts in the
rooted descendant components. -/
noncomputable def generationCount (bonds : Set (Sym2 V))
    (x : m.network.neighborSet m.root) (n : ℕ) : ℕ :=
  (m.openDescendants bonds x ∩ m.generation x n).ncard

end Model

end Domains.Biology.Biochemistry.FloryStockmayer
