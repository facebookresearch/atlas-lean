/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-!
# Quartet distance and caterpillars

Definitions for comparing unrooted binary trees with the same leaf labels.
-/

@[expose] public section

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace Cslib.Bioinformatics.Phylogenetics.Splits

variable {X : Type}

open Classical in
/-- The **quartet distance** between two unrooted binary trees on the same finite taxon set
counts four-element subsets on which the trees have no common resolution. Each tree induces
one resolution per subset, given by the split into two pairs across a tree edge. With fewer
than four taxa the distance is zero.

Source: [N. Alon, H. Naves and B. Sudakov, *On the maximum quartet distance between
phylogenetic trees* (§§1–2)][alon2015quartet] (not read; unverified). -/
noncomputable def quartetDistance [Fintype X] [DecidableEq X] (S T : UnrootedBinaryTree X) : ℕ :=
  ((quartets (X := X)).filter fun q =>
    ¬ ∃ ρ ∈ resolutions q, Induces S q ρ ∧ Induces T q ρ).card

/-- An unrooted binary tree is a **caterpillar** if one simple path contains all its
internal vertices, that is, all vertices of degree three. The path may have length zero.

Source: [N. Alon, H. Naves and B. Sudakov, *On the maximum quartet distance between
phylogenetic trees* (§§1–2)][alon2015quartet] (not read; unverified). -/
def IsCaterpillar (T : UnrootedBinaryTree X) : Prop :=
  ∃ (a b : T.V) (p : T.G.Walk a b), p.IsPath ∧ ∀ v, T.G.degree v = 3 → v ∈ p.support

end Cslib.Bioinformatics.Phylogenetics.Splits
