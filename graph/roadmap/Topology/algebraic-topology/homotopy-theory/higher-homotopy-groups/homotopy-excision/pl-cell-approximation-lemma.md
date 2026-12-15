# Piecewise-linear approximation lemma on an attached cell

Let $W$ be a [topological space](../../../../topological-spaces/topological-space.md), let $Z$ be obtained from $W$ by attaching a $k$-cell $e^k$ ($k \ge 1$), and let $f \colon I^n \to Z$ be a [continuous map](../../../../topological-spaces/continuous-map.md) from the $n$-dimensional unit cube $I^n = [0,1]^n$ ($n \ge 0$). Then $f$ is homotopic relative to $f^{-1}(W)$ to a continuous map $f_1 \colon I^n \to Z$ for which there exists a $k$-simplex $\Delta^k \subseteq e^k$ (under an identification of the open cell $e^k$ with $\mathbb{R}^k$) such that $f_1^{-1}(\Delta^k)$ is a union of finitely many convex polyhedra in $I^n$, on each of which $f_1$ is the restriction of an affine-linear surjection $\mathbb{R}^n \to \mathbb{R}^k$.

## Depends on

- [Topological space](../../../../topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../topological-spaces/continuous-map.md)

## Proof depends on

- [Compact subset](../../../../compactness/compact-subsets/compact-subset.md)

## Expansion

- Define homotopy relative to a subset $A$ (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, Lemma 4.10, p. 350).
- Define attaching a $k$-cell $e^k$ to a topological space $W$ (used without definition in Hatcher, *Algebraic Topology*, Chapter 0, p. 5, and Section 4.1, Lemma 4.10, p. 350).
- Define a convex polyhedron in $\mathbb{R}^n$ (Hatcher, *Algebraic Topology*, Section 4.1, p. 350).
- Define a $k$-simplex in $\mathbb{R}^k$ (used without definition in Hatcher, *Algebraic Topology*, Section 4.2, proof of Theorem 4.23, p. 361).
- Prove that every continuous map on a [compact subset](../../../../compactness/compact-subsets/compact-subset.md) of $\mathbb{R}^n$ is uniformly continuous (used without proof in Hatcher, *Algebraic Topology*, Section 4.1, proof of Lemma 4.10, p. 350).
- Prove that an $n$-dimensional cube can be subdivided inductively into simplices by coning from the center of each cube to the triangulated boundary of lower-dimensional cubes (Hatcher, *Algebraic Topology*, Section 4.1, proof of Lemma 4.10, p. 351).

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.1, Lemma 4.10, pp. 350–351, and Section 4.2, proof of Theorem 4.23, p. 361; author's online edition, <https://pi.math.cornell.edu/~hatcher/AT/ATch4.pdf>.
