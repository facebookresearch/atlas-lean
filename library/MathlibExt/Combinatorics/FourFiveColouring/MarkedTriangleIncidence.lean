/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TriangleIncidence
public import MathlibExt.Combinatorics.FourFiveColouring.MarkedTriangleDegrees

/-!
# The marked-triangle chart

The mixed-stratum counts apply directly to a marked triangle, with its base coloured by the
secondary colour and both edges at the mark coloured by the primary colour. Its support is
definitionally the support of the simultaneous degree-regularity construction.
-/

@[expose] public section

namespace FourFiveColouring

namespace MarkedTriangleIncidence

open Finset TriangleIncidence MarkedTriangleDegrees

/-- **A two-coloured marked triangle.** A label consists of a three-element vertex set $T$, a
distinguished vertex $a\in T$ and two distinct, ordered colours $i,j$. Colour $i$ belongs to the
two edges at $a$ and $j$ to the opposite edge.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Label (V C : Type*) where
  /-- **Underlying triangle.** The three-element set $T$ records the vertices of the labelled
  triangle without choosing an order.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  triangle : Finset V
  /-- **Marked vertex.** The vertex $a\in T$ is the common endpoint of the two primary-colour
  edges.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  mark : V
  /-- **Repeated colour.** The primary colour $i$ is used on both edges incident to the marked
  vertex.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  primary : C
  /-- **Base colour.** The secondary colour $j\ne i$ is used on the edge opposite the mark.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  secondary : C
  /-- **Three vertices per label.** The carrier $T$ of the label satisfies $|T|=3$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  three : triangle.card = 3
  /-- **Incidence of the mark.** The distinguished vertex $a$ belongs to the triangle carrier $T$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  inside : mark ∈ triangle
  /-- **Distinct colours in a label.** The primary and secondary colours satisfy $i\ne j$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  different : primary ≠ secondary
  deriving DecidableEq

/-- **Incidence model of a two-coloured triangle.** The label $(T,a,i,j)$ uses carrier $T$,
assigns $i$ on edges touching $a$ and $j$ on the remaining edge, and occupies the copies in
$T\times\{i\}$ and $(T\setminus\{a\})\times\{j\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def chart (V C : Type*) [DecidableEq V] [DecidableEq C] : Chart (Label V C) V C where
  verts := Label.triangle
  colour e x y := if x = e.mark ∨ y = e.mark then e.primary else e.secondary
  copies e := keptCopies e.triangle e.mark e.primary e.secondary
  tri := Label.three
  uses := by
    intro e x hx y _ _
    split
    · exact mem_union_left _ (mem_product.mpr ⟨hx,mem_singleton_self _⟩)
    · rename_i hh
      exact mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hh (Or.inl h),hx⟩,
        mem_singleton_self _⟩)

/-- **Coordinates occupied by a marked triangle.** The support of the incidence model for
$(T,a,i,j)$ is the disjoint union of the pairs of vertices of $T$ and the copies it occupies in
colours $i,j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem support_eq {V C : Type*} [DecidableEq V] [DecidableEq C] (e : Label V C) :
    (chart V C).support e = gadgetSupport e.triangle e.mark e.primary e.secondary := rfl

end MarkedTriangleIncidence

attribute [inherit_doc MarkedTriangleIncidence.chart] MarkedTriangleIncidence.chart.eq_1

end FourFiveColouring
