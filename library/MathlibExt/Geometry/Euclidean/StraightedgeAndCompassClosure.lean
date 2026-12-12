/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

/-!
# Straightedge-and-compass point constructions as a least closed set

A point of the real Euclidean plane is constructible from a finite seed `S` of at least two
points exactly when it is in `S` or arises by marking a point in a finite intersection of
two curves drawn through constructible points: a line through two distinct constructible
points, or a circle centered at a constructible point through a different constructible
point. Tangencies are allowed and either point of a two-point intersection may be chosen;
coincident curves never contribute, as their intersection is infinite. Line–circle
intersections are always finite. Moreover `constructiblePoints S hS` is the least such set:
every set containing `S` and closed under the three marking rules contains it. This least
fixed-point characterization rules out non-minimal fixed points such as the whole plane.

## References

* Thomas W. Judson, [*Abstract Algebra: Theory and Applications, Remixed!*](https://openmathbooks.org/aatar/section-constructions.html),
  remixed by Oscar Levin, Annual Remixed Edition 2020, §8.1.3, “Constructible Numbers,” for
  constructions from the unit seed and the line/circle intersection operations.
* Euclid, [*Elements*, Book I, Proposition 2](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI2.html),
  D. E. Joyce's edition and guide, for the collapsing-compass convention; see also Godfried
  Toussaint, *A new look at Euclid's second proposition*, *The Mathematical Intelligencer*
  15(3) (1993), 12–23.
* Vladimir Uspenskiy and Alexander Shen, [*Algorithms and Geometric Constructions*](https://arxiv.org/abs/1805.12579v1),
  arXiv v1, May 31, 2018, §2, for finite point derivations from a finite configuration.
-/

@[expose] public section

namespace MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

/-- A set `T` of points of the real Euclidean plane is closed under the straightedge-and-compass
marking rules when every point of a finite line–line or circle–circle intersection, and every
point of a line–circle intersection, lies in `T` whenever the curves are determined by points
of `T`: each line by two distinct points and each circle by its center and a different point
on it. Line–circle intersections are always finite, so that rule needs no finiteness
hypothesis. -/
def IsStraightedgeAndCompassClosed (T : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ a b c d p : EuclideanSpace ℝ (Fin 2), a ∈ T → b ∈ T → c ∈ T → d ∈ T → a ≠ b →
    c ≠ d →
    ((line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (line[ℝ, c, d] : Set _)).Finite →
    p ∈ (line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩ (line[ℝ, c, d] : Set _) → p ∈ T) ∧
  (∀ a b c d p : EuclideanSpace ℝ (Fin 2), a ∈ T → b ∈ T → c ∈ T → d ∈ T → a ≠ b →
    c ≠ d → p ∈ (line[ℝ, a, b] : Set _) ∩ Metric.sphere c (dist c d) → p ∈ T) ∧
  (∀ a b c d p : EuclideanSpace ℝ (Fin 2), a ∈ T → b ∈ T → c ∈ T → d ∈ T → a ≠ b →
    c ≠ d → (Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)).Finite →
    p ∈ Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d) → p ∈ T)

/-- **Constructible points as the least closed set.** Let $S$ be a finite set of points of
the real Euclidean plane $\mathbb{R}^2$ with at least two points. A point $p$ is
constructible from $S$ (an element of $C(S)$) if and only if either $p \in S$, or $p$ can
be marked in one move from constructible points: $p$ lies in the finite intersection of
the line through two distinct constructible points with the line through two distinct
constructible points; or $p$ lies in the intersection of such a line with the circle
centered at a constructible point through a different constructible point; or $p$ lies in
the finite intersection of two such circles. Moreover $C(S)$ is the least set containing
$S$ and closed under these marking rules: every such set contains $C(S)$. Membership of
$p$ witnesses that the intersection is nonempty. Line–circle intersections are always
finite, so that case needs no finiteness hypothesis; tangencies are allowed and either
point of a two-point intersection may be chosen, while coincident curves never contribute
since their intersection is infinite. The circle rule uses only its center and a point on
it (the collapsing compass). Euclid, *Elements*, Book I, Proposition 2, constructs an equal
segment from a given point, so the collapsing compass and the distance-transfer convention yield
the same constructible points after finitely many moves, though not the same single move. Since
$S$ is a `Finset`, $2 \le S.card$ says that $S$ contains at least two distinct points.

Sources: Thomas W. Judson (remixed by Oscar Levin), *Abstract Algebra: Theory and
Applications, Remixed!*, §8.1.3, for constructions from the unit seed; Vladimir Uspenskiy and
Alexander Shen, *Algorithms and Geometric Constructions*, §2, for constructions from a finite
configuration of points; Euclid, *Elements*, Book I, Proposition 2 (D. E. Joyce's guide);
Godfried Toussaint, *The Mathematical Intelligencer* 15(3) (1993), 12–23. -/
theorem mem_constructiblePoints_iff_and_induction
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {hS : 2 ≤ S.card} :
    (∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ constructiblePoints S hS ↔
        p ∈ S ∨
        (∃ a b c d : EuclideanSpace ℝ (Fin 2),
          a ∈ constructiblePoints S hS ∧
          b ∈ constructiblePoints S hS ∧
          c ∈ constructiblePoints S hS ∧
          d ∈ constructiblePoints S hS ∧
          a ≠ b ∧
          c ≠ d ∧
          ((line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩
            (line[ℝ, c, d] : Set _)).Finite ∧
          p ∈ (line[ℝ, a, b] : Set _) ∩ (line[ℝ, c, d] : Set _)) ∨
        (∃ a b c d : EuclideanSpace ℝ (Fin 2),
          a ∈ constructiblePoints S hS ∧
          b ∈ constructiblePoints S hS ∧
          c ∈ constructiblePoints S hS ∧
          d ∈ constructiblePoints S hS ∧
          a ≠ b ∧
          c ≠ d ∧
          p ∈ (line[ℝ, a, b] : Set _) ∩ Metric.sphere c (dist c d)) ∨
        (∃ a b c d : EuclideanSpace ℝ (Fin 2),
          a ∈ constructiblePoints S hS ∧
          b ∈ constructiblePoints S hS ∧
          c ∈ constructiblePoints S hS ∧
          d ∈ constructiblePoints S hS ∧
          a ≠ b ∧
          c ≠ d ∧
          (Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)).Finite ∧
          p ∈ Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d))) ∧
    (∀ T : Set (EuclideanSpace ℝ (Fin 2)),
      (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T →
        IsStraightedgeAndCompassClosed T → constructiblePoints S hS ⊆ T)
 := by
  let R : EuclideanSpace ℝ (Fin 2) → Prop := fun p =>
      p ∈ S ∨
      (∃ a b c d : EuclideanSpace ℝ (Fin 2),
        a ∈ constructiblePoints S hS ∧
        b ∈ constructiblePoints S hS ∧
        c ∈ constructiblePoints S hS ∧
        d ∈ constructiblePoints S hS ∧
        a ≠ b ∧
        c ≠ d ∧
        ((line[ℝ, a, b] : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (line[ℝ, c, d] : Set _)).Finite ∧
        p ∈ (line[ℝ, a, b] : Set _) ∩ (line[ℝ, c, d] : Set _)) ∨
      (∃ a b c d : EuclideanSpace ℝ (Fin 2),
        a ∈ constructiblePoints S hS ∧
        b ∈ constructiblePoints S hS ∧
        c ∈ constructiblePoints S hS ∧
        d ∈ constructiblePoints S hS ∧
        a ≠ b ∧
        c ≠ d ∧
        p ∈ (line[ℝ, a, b] : Set _) ∩ Metric.sphere c (dist c d)) ∨
      (∃ a b c d : EuclideanSpace ℝ (Fin 2),
        a ∈ constructiblePoints S hS ∧
        b ∈ constructiblePoints S hS ∧
        c ∈ constructiblePoints S hS ∧
        d ∈ constructiblePoints S hS ∧
        a ≠ b ∧
        c ≠ d ∧
        (Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d)).Finite ∧
        p ∈ Metric.sphere a (dist a b) ∩ Metric.sphere c (dist c d))
  have back : ∀ p, R p → p ∈ constructiblePoints S hS := by
    intro p hp
    rcases hp with h | ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hf, hp⟩ |
      ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hp⟩ | ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hf, hp⟩
    · exact mem_constructiblePoints_of_mem h
    · exact mem_constructiblePoints_of_line_inter_line ha hb hc hd hab hcd hf hp
    · exact mem_constructiblePoints_of_line_inter_circle ha hb hc hd hab hcd hp
    · exact mem_constructiblePoints_of_circle_inter_circle ha hb hc hd hab hcd hf hp
  have fwd : constructiblePoints S hS ⊆ {p | R p} := by
    refine constructiblePoints_subset (fun p hp => Or.inl hp) ?_ ?_ ?_
    · intro a b c d p ha hb hc hd hab hcd hf hp
      exact Or.inr (Or.inl ⟨a, b, c, d, back a ha, back b hb, back c hc, back d hd, hab, hcd, hf,
        hp⟩)
    · intro a b c d p ha hb hc hd hab hcd hp
      exact Or.inr (Or.inr (Or.inl ⟨a, b, c, d, back a ha, back b hb, back c hc, back d hd, hab,
        hcd, hp⟩))
    · intro a b c d p ha hb hc hd hab hcd hf hp
      exact Or.inr (Or.inr (Or.inr ⟨a, b, c, d, back a ha, back b hb, back c hc, back d hd, hab,
        hcd, hf, hp⟩))
  refine ⟨fun p => ⟨fun hp => fwd hp, back p⟩, fun T hST hT => ?_⟩
  exact constructiblePoints_subset hST (fun a b c d p => hT.1 a b c d p)
    (fun a b c d p => hT.2.1 a b c d p) (fun a b c d p => hT.2.2 a b c d p)

end MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
