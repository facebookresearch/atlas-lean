/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.AssociativeModalLogic

/-!
# Disjointive associative frames and models

A disjointive associative frame is a set with an associative composition, sending two points to a
set of points, and an operation on sets of points that sends every set to a set disjoint from it.
A disjointive associative model adds a valuation of the propositional letters.

## Implementation notes

* The set $S$ is a type `S`; the composition $\circ$ is the field `comp : S → S → Set S` and the
  operation $N$ is the field `neg : Set S → Set S`.
* `setComp comp X Z` is the composition $X \circ Z$ of two sets of points. The associativity field
  compares `setComp comp (comp x y) {z}` with `setComp comp {x} (comp y z)`, which are
  $(x \circ y) \circ z$ and $x \circ (y \circ z)$.
* Related declarations: `AssociativeModalLogic.Frame`, `AssociativeModalLogic.Frame.diamond`,
  `AssociativeModalLogic.Frame.IsAssociative`, `AssociativeModalLogic.Frame.complexAlgebra`,
  `AssociativeModalLogic.Frame.diamond_assoc`, `MathlibExt.Logic.PositiveRelevant.Frame` and
  `MathlibExt.Logic.PositiveRelevant.Frame.Prefix`.

## References

* [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched implications is
  undecidable*][galatos2026bi] (not read; unverified)
-/

public section

namespace Cslib.Logic.BI

variable {S : Type*}

/-- **Composition of sets of points.** For a map $\circ$ sending two points of $S$ to a subset of
$S$, the composition of two subsets $X, Z \subseteq S$ is
$X \circ Z = \bigcup \{x \circ z : x \in X,\ z \in Z\}$.

Source: [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched
implications is undecidable* (Section 3, Definition 15 (p. 46:7))][galatos2026bi] (not read;
unverified). -/
abbrev setComp (comp : S → S → Set S) : Set S → Set S → Set S :=
  AssociativeModalLogic.Frame.diamond
    (AssociativeModalLogic.Frame.ofRelation fun w u z => w ∈ comp u z)

/-- **Disjointive associative frames.** A disjointive associative frame is a triple
$(S, \circ, N)$ of a set $S$, a map $\circ : S \times S \to \mathcal P(S)$ and a map
$N : \mathcal P(S) \to \mathcal P(S)$ such that, for all $x, y, z \in S$ and all $X \subseteq S$,

$$(x \circ y) \circ z = x \circ (y \circ z) \qquad \text{and} \qquad X \cap N(X) = \varnothing,$$

where the composition is extended to subsets by
$X \circ Z = \bigcup \{x \circ z : x \in X,\ z \in Z\}$, with $X \circ z = X \circ \{z\}$ and
$x \circ Z = \{x\} \circ Z$.

Source: [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched
implications is undecidable* (Section 3, Definition 15 (p. 46:7))][galatos2026bi] (not read;
unverified). -/
structure DisjointiveAssociativeFrame (S : Type*) where
  /-- The composition $\circ$, sending two points to a set of points. -/
  comp : S → S → Set S
  /-- The disjointive operation $N$ on sets of points. -/
  neg : Set S → Set S
  /-- For all points $x, y, z$: $(x \circ y) \circ z = x \circ (y \circ z)$. -/
  assoc (x y z : S) : setComp comp (comp x y) {z} = setComp comp {x} (comp y z)
  /-- For every set of points $X$: $X \cap N(X) = \varnothing$. -/
  inter_neg (X : Set S) : X ∩ neg X = ∅

/-- **Disjointive associative models.** A disjointive associative model is a pair
$(\mathfrak F, V)$ of a disjointive associative frame $\mathfrak F = (S, \circ, N)$ and a valuation
$V : P \to \mathcal P(S)$ of a set $P$ of propositional letters.

Source: [N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, *The logic of bunched
implications is undecidable* (Section 3, Definition 15 (p. 46:7))][galatos2026bi] (not read;
unverified). -/
structure DisjointiveAssociativeModel (S P : Type*) where
  /-- The frame $\mathfrak F$. -/
  frame : DisjointiveAssociativeFrame S
  /-- The valuation $V$, sending each propositional letter to a set of points. -/
  val : P → Set S

/-- **Associativity of the composition as associativity of a ternary frame.** For a map $\circ$
sending two points of $S$ to a subset of $S$, the equations
$(x \circ y) \circ z = x \circ (y \circ z)$ hold for all $x, y, z \in S$ if and only if the
following holds for all $w, x, y, z \in S$: there is $u$ with $u \in x \circ y$ and
$w \in u \circ z$ exactly when there is $v$ with $v \in y \circ z$ and $w \in x \circ v$. The latter
is the associativity of the frame for one binary diamond whose relation holds of $(w, u, z)$
exactly when $w \in u \circ z$.

Source: derived here. -/
theorem setComp_assoc_iff_isAssociative (comp : S → S → Set S) :
    (∀ x y z, setComp comp (comp x y) {z} = setComp comp {x} (comp y z)) ↔
      AssociativeModalLogic.Frame.IsAssociative
        (AssociativeModalLogic.Frame.ofRelation fun w u z => w ∈ comp u z) := by
  have key : ∀ x y z w,
      (w ∈ setComp comp (comp x y) {z} ↔ ∃ u, w ∈ comp u z ∧ u ∈ comp x y) ∧
        (w ∈ setComp comp {x} (comp y z) ↔ ∃ v, w ∈ comp x v ∧ v ∈ comp y z) := by
    intro x y z w
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨u, _, hu, rfl, hw⟩
      exact ⟨u, hw, hu⟩
    · rintro ⟨u, hw, hu⟩
      exact ⟨u, z, hu, rfl, hw⟩
    · rintro ⟨_, v, rfl, hv, hw⟩
      exact ⟨v, hw, hv⟩
    · rintro ⟨v, hw, hv⟩
      exact ⟨x, v, rfl, hv, hw⟩
  constructor
  · intro h w x y z
    have hw := Set.ext_iff.mp (h x y z) w
    rw [(key x y z w).1, (key x y z w).2] at hw
    exact hw
  · intro h x y z
    ext w
    rw [(key x y z w).1, (key x y z w).2]
    exact h w x y z

end Cslib.Logic.BI
