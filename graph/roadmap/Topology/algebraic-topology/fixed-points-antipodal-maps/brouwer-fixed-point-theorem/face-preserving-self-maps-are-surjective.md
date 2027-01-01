# Self-maps of a product of simplices that preserve the faces are surjective

Let $P = \Delta^{k_1} \times \dots \times \Delta^{k_r}$ be a product of standard simplices, where
$\Delta^k = \{x \in [0, \infty)^{k+1} : x_0 + \dots + x_k = 1\}$, and let $f \colon P \to P$ be a continuous map with the following property: if a coordinate of a
point $p \in P$ is $0$, then the same coordinate of $f(p)$ is $0$. Then $f$ is surjective.

In other words, a continuous self-map of $P$ that maps each face of $P$ into itself is surjective.

## Depends on

- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md), for the second formulation

## Proof depends on

- [Continuous self-maps of a convex polytope that preserve the faces are surjective](face-preserving-self-maps-of-a-convex-polytope.md)

## Expansion

What is left is to describe the faces of $P$: each nonempty face is the set of the points of $P$ at which the coordinates in some set are $0$. The [linked page](face-preserving-self-maps-of-a-convex-polytope.md) has the general case and the comparison with the lemma of Knaster, Kuratowski and Mazurkiewicz.

## Sources

- The proof is derived here from Brouwer's fixed-point theorem.
