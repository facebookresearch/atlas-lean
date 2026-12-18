# The cone of the signed inclusion resolves the sum

Let $R=k[x_1,\ldots,x_n]$ over a field $k$. Grade $R$ by total degree or by exponent vectors, so $x_r$ has degree $1$ or the $r$th unit vector, respectively. Let $I,J,K$ be monomial ideals with $I=J+K$ and $G(I)=G(J)\sqcup G(K)$, where $G(L)$ is the minimal set of monomial generators of $L$.

Take minimal graded free resolutions $F,G,H$ of $J\cap K,J,K$, respectively, and a degree-preserving chain map $a:F\to G\oplus H$ lifting $f\mapsto(f,-f)$. Its cone with augmentation induced by addition is a graded free resolution of the ideal $I$. Its term in homological degree $i\geq0$ is

$$
G_i\oplus H_i\oplus F_{i-1},\qquad F_{-1}=0.
$$

Only the homological index shifts. Minimality of the cone is not assumed.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Monomial ideals in a polynomial ring](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/monomial-ideal.md)
- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Integer-graded modules](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md)
- [Multigraded modules over a polynomial ring](../multigraded-polynomial-modules/multigraded-polynomial-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Minimal graded resolution](../../../not-yet-classified/minimal-graded-resolution/minimal-resolution.md), for the total grading.
- [Multigraded free resolution](../multigraded-free-modules-and-graded-free-resolut/multigraded-free-resolution.md)
- [Degree-zero homomorphisms of multigraded modules](../multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md)
- [The signed intersection sequence](signed-intersection-sequence.md)
- [Homological mapping cone of a chain map](homological-cone.md)

## Proof depends on

- [The signed intersection sequence](signed-intersection-sequence.md)
- [Short exact sequence of chain complexes](../../../../Algebra/modules/short-exact-sequence-chain-complexes.md)
- [Homology modules of a chain complex](../../../../CategoryTheory/homological-algebra/classes-of-concrete-module-cycles/homology-of-chain-complex.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)

## Expansion

Lift the signed inclusion through the augmentations on homogeneous basis elements. For exactness use the short exact sequence of complexes from the target into the cone and then onto the shifted source, identifying degree-zero homology with the cokernel of the inclusion.

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://arxiv.org/pdf/0807.2185v1), arXiv:0807.2185v1, §2, pp. 2–3, grading conventions and proof of Proposition 2.1, (a) ⇔ (c).
- Adam Van Tuyl, [*A Beginner’s Guide to Edge and Cover Ideals*](https://ms.mcmaster.ca/~vantuyl/papers/MONICA_Lectures.pdf), MONICA lecture notes, submitted version of 13 February 2012, §2.1, p. 17, the three resolutions and the cone before Definition 2.15, for the total grading.
- Jürgen Herzog and Yukihide Takayama, [*Resolutions by mapping cones*](https://arxiv.org/pdf/math/0101081v1), arXiv:math/0101081v1 (10 January 2001), §1, paragraph after Example 1.4, p. 4, for the homological cone convention. Published in [*Homology, Homotopy and Applications* **4** (2002), no. 2, 277–294](https://doi.org/10.4310/hha.2002.v4.n2.a13) (not read; unverified).
