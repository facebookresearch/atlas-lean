# Tate cohomology of ℤ in degrees zero and one

Let $G$ be a finite group of order $(G : 1)$, and let $\mathbb{Z}$ carry the trivial action of $G$. Then

$$
\hat H^0(G, \mathbb{Z}) = \mathbb{Z}/(G : 1)\mathbb{Z} \qquad \text{and} \qquad H^1(G, \mathbb{Z}) = 0,
$$

where $\hat H^0$ is the [Tate cohomology](tate-cohomology.md) group in degree $0$ and $H^1$ the first cohomology group
(equal to $\hat H^1$).

The proof is Milne's: the invariants of $\mathbb{Z}$ are all of $\mathbb{Z}$ and the norm is multiplication by
$(G : 1)$, which gives $\hat H^0$; and $H^1(G, \mathbb{Z})$ is the group of homomorphisms $G \to \mathbb{Z}$, which is
zero because $G$ is finite and $\mathbb{Z}$ is torsion-free. Pinned Mathlib's `groupCohomology.H1IsoOfIsTrivial` is
this description of $H^1$ for a trivial representation.

## Depends on

- [Tate cohomology groups of a finite group](tate-cohomology.md), for $\hat H^0(G, \mathbb{Z}) =
  \mathbb{Z}^G / N(\mathbb{Z})$ and for $H^1$ as $\hat H^1$

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020), <https://www.jmilne.org/math/CourseNotes/CFT.pdf>:
  Chapter II, Lemma 3.3(b), p. 80, with its proof, p. 80, which uses Example 1.18(a) for $H^1$ with trivial
  coefficients.
