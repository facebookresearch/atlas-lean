/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.CyclicWedge
public import MathlibExt.Topology.Sphere.StandardCover
public import MathlibExt.AlgebraicTopology.CellularCohomology.CyclicWedge

/-!
# Deck-invariant cellular cohomology of the cyclic circle–sphere cover

A geometric deck transformation is identified from its value on one vertex. This labels
its pullback on the cellular model without requiring a supplied permutation of the sheets.

## References

* Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.G, Example 3G.2, printed p. 322.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace CyclicWedgeCover

variable {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y] (y₀ : Y) (n : ℕ) [NeZero n]

abbrev indexOf (g : deck (projection y₀ n)) : ZMod n := ((deckEquiv y₀ n).symm g).toAdd

private lemma rotate_index (g : deck (projection y₀ n)) : rotate y₀ n (indexOf y₀ n g) = g :=
  (deckEquiv_apply y₀ n _).symm.trans ((deckEquiv y₀ n).apply_symm_apply g)

/-- **A deck transformation on the marked cells of the cyclic cover.** For the circle with
a path-connected space attached over each $n$-torsion point, a deck transformation has a
unique rotation label $a$ modulo $n$. It carries the entire attached copy $j$ pointwise to
copy $a+j$, preserving its internal coordinates, and parametrically carries the oriented
edge $j$ to edge $a+j$, including the edge closing the circle.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, for the cyclic permutation of
sphere attachments. The parametrized statement for pointed spaces is derived here. -/
theorem marked_cells (g : deck (projection y₀ n)) (j : ZMod n) :
    (∀ y, g • attached y₀ n j y = attached y₀ n (indexOf y₀ n g + j) y) ∧
    (∀ t, g • edge y₀ n j t = edge y₀ n (indexOf y₀ n g + j) t) := by
  constructor
  · intro y; nth_rw 1 [← rotate_index y₀ n g]; apply rotate_attached
  · intro t; nth_rw 1 [← rotate_index y₀ n g]; apply rotate_edge

namespace Cellular

variable (G : Type*) [AddCommGroup G] (k : ℕ)

abbrev deckPull (g : deck (projection y₀ n)) : cover G n k ⟶ cover G n k :=
  rotation G n k (indexOf y₀ n g)

omit [PathConnectedSpace Y] in
lemma coboundary_on_edge (v : total y₀ n → G) (i : ZMod n) :
    difference G n (fun j => v (edge y₀ n j 0)) i = v (edge y₀ n i 1) - v (edge y₀ n i 0) := by
  rw [difference_apply]; simp

/-- **Invariant cohomology for the full deck group of the decorated cover.** For the $n$-sheet
cover of a circle with a path-connected pointed space $Y$ attached over each $n$-torsion point,
label each deck transformation by its rotation and let it act on the cellular complex of the
sphere-decorated cover, with sphere dimension $s=k+2\ge2$, using its marked vertices, oriented
edges and sphere cells. A class in that complex is fixed by every geometric deck transformation
precisely when it is the pullback of a base class in degrees zero and $s$. Every degree-one class
is fixed, but only classes of total edge value in $nG$ are pulled back, for any abelian
coefficient group $G$. Only the deck group of the cover enters, and it is cyclic of order $n$ for
every such $Y$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.G, Example 3G.2, printed p. 322, is the special case where $Y$ is the
sphere of dimension $s$, so that the complex is the cellular model of the cover itself. The marked
cochain description uses one high-dimensional cell on each attached sphere. -/
theorem full_deck_image :
    (∀ x : (cover G n k).homology 0, x ∈ Set.range (homologyMap (pull G n k) 0) ↔
      ∀ g, homologyMap (deckPull y₀ n G k g) 0 x = x) ∧
    (∀ (x : (cover G n k).homology 1) g, homologyMap (deckPull y₀ n G k g) 1 x = x) ∧
    (∀ x, x ∈ Set.range (homologyMap (pull G n k) 1) ↔ ∃ v : G, n • v = coverOne G n k x) ∧
    (∀ x : (cover G n k).homology (k + 2),
      x ∈ Set.range (homologyMap (pull G n k) (k + 2)) ↔
        ∀ g, homologyMap (deckPull y₀ n G k g) _ x = x) := by
  have eqv (i : ℕ) (x : (cover G n k).homology i) :
      x ∈ fixedClasses G n k i ↔ ∀ g, homologyMap (deckPull y₀ n G k g) i x = x := by
    refine ⟨fun h g => h (indexOf y₀ n g), fun h a => ?_⟩
    have e := h (deckEquiv y₀ n (Multiplicative.ofAdd a))
    simpa only [deckPull, indexOf, MulEquiv.symm_apply_apply, toAdd_ofAdd] using e
  obtain ⟨zero, _, one, top⟩ := image_and_invariants G n k
  exact ⟨fun x => by rw [zero]; exact eqv 0 x, fun x g => (rotation_classes G n k _).2.1 x, one,
    fun x => by rw [top]; exact eqv _ x⟩

end Cellular
end CyclicWedgeCover
