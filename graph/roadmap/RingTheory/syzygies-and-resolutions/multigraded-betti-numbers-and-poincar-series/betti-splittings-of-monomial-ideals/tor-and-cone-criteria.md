# Tor vanishing and minimality of the cone for a Betti splitting

Let $R=k[x_1,\ldots,x_n]$ over a field $k$. Grade $R$ by total degree or by exponent vectors, so $x_r$ has degree $1$ or the $r$th unit vector, respectively. Let $I,J,K$ be monomial ideals with $I=J+K$ and $G(I)=G(J)\sqcup G(K)$, where $G(L)$ is the minimal set of monomial generators of $L$.

Write $T_{i,j}(M)=\operatorname{Tor}_i^R(k,M)_j$ for internal degree $j$, with $k=R/(x_1,\ldots,x_n)$ and $T_{-1,j}(M)=0$. Put $A=J\cap K$ and $\varphi(f)=(f,-f)$ in $J\oplus K$. Take minimal graded free resolutions $F,G,H$ of $A,J,K$, respectively, and a degree-preserving chain map $a:F\to G\oplus H$ lifting $\varphi$.

The following are equivalent:

1. The sum $I=J+K$ is a Betti splitting.
2. For every $i\geq0$ and $j$, the map induced by $\varphi$ is zero:

    $$
    T_{i,j}(A)\longrightarrow T_{i,j}(J)\oplus T_{i,j}(K).
    $$

3. The mapping cone of $a$, augmented by addition, is a minimal graded free resolution of $I$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Monomial ideals in a polynomial ring](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/monomial-ideal.md)
- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Integer-graded modules](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md)
- [Multigraded modules over a polynomial ring](../multigraded-polynomial-modules/multigraded-polynomial-module.md)
- [Augmentation of the polynomial ring](../multigraded-betti-numbers-after-residue-field-ba/zero-eval.md)
- [Tor module](../../../../Algebra/not-yet-classified/serre-positivity-conjecture/tor-module.md)
- [Multigraded Betti number](../multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md), in the exponent grading.
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Minimal graded resolution](../../../not-yet-classified/minimal-graded-resolution/minimal-resolution.md), for the total grading.
- [Multigraded free resolution](../multigraded-free-modules-and-graded-free-resolut/multigraded-free-resolution.md)
- [Degree-zero homomorphisms of multigraded modules](../multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md)
- [The signed intersection sequence](signed-intersection-sequence.md)
- [Betti splitting of a monomial ideal](betti-splitting.md)
- [Homological mapping cone of a chain map](homological-cone.md)

## Proof depends on

- [The Tor sequence in each internal degree](tor-sequence-in-each-degree.md)
- [The first nonzero inclusion map lowers a Betti number](first-nonzero-tor-map.md)
- [Alternating dimensions in a finite exact sequence](dimensions-in-a-finite-exact-sequence.md)
- [Rank of a product of two finite free modules](rank-of-a-binary-product.md)
- [The cone of the signed inclusion resolves the sum](cone-resolves-the-sum.md)
- [Counts of degree shifts](../../../not-yet-classified/minimal-graded-resolution/betti.md), for the total grading.
- [Base change of a resolution to the residue field](../multigraded-betti-numbers-after-residue-field-ba/base-changed-complex.md)
- [Degree pieces of the base-changed resolution](../multigraded-betti-numbers-after-residue-field-ba/base-changed-degree-piece.md)

## Expansion

Compare the number of degree-$j$ basis vectors in each cone term with the dimension of its homology after tensoring with the residue field. The remaining minimality test identifies equality in every bidegree with vanishing of the reduced differentials.

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://arxiv.org/pdf/0807.2185v1), arXiv:0807.2185v1, §2, Proposition 2.1(a)–(c) and its proof, p. 3.
- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://doi.org/10.1090/S0002-9939-09-09929-8), *Proceedings of the American Mathematical Society* **137** (2009), no. 10, 3271–3282 (not read; unverified).
