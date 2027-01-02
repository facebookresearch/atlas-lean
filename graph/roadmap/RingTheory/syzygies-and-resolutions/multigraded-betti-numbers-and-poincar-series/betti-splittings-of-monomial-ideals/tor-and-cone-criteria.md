# Tor vanishing and minimality of the cone for a Betti splitting

Let $R=k[x_1,\ldots,x_n]$ over a field $k$. Grade $R$ by total degree or by exponent vectors, so $x_r$ has degree $1$ or the $r$th unit vector, respectively. Let $I,J,K$ be monomial ideals with $I=J+K$ and $G(I)=G(J)\sqcup G(K)$, where $G(L)$ is the minimal set of monomial generators of $L$.

Write $T_{i,j}(M)=\operatorname{Tor}_i^R(k,M)_j$ for internal degree $j$, with $k=R/(x_1,\ldots,x_n)$ and $T_{-1,j}(M)=0$. Put $A=J\cap K$ and $\varphi(f)=(f,-f)$ in $J\oplus K$. Take minimal graded free resolutions $F,G,H$ of $A,J,K$, respectively, and a degree-preserving chain map $a:F\to G\oplus H$ lifting $\varphi$.

In both the total grading and the exponent grading, minimality of a graded free resolution $C$ means that every differential $d_i:C_i\to C_{i-1}$ for $i\ge1$ has image in $\mathfrak m C_{i-1}$, where $\mathfrak m=(x_1,\ldots,x_n)$. Equivalently, every $1_k\otimes d_i$ is zero over $k=R/\mathfrak m$. The augmentation is not tested.

The following are equivalent:

1. The sum $I=J+K$ is a Betti splitting.
2. For every $i\geq0$ and $j$, the map induced by $\varphi$ is zero:

    $$
    T_{i,j}(A)\longrightarrow T_{i,j}(J)\oplus T_{i,j}(K).
    $$

3. The mapping cone of $a$, augmented by addition, is a minimal graded free resolution of $I$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Monomial ideals in a polynomial ring](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/monomial-ideal.md)
- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Integer-graded modules](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/graded-module-cat.md)
- [Multigraded modules over a polynomial ring](../multigraded-polynomial-modules/multigraded-polynomial-module.md)
- [Augmentation of the polynomial ring](../multigraded-betti-numbers-after-residue-field-ba/zero-eval.md)
- [Tor module](../../../../Algebra/not-yet-classified/serre-positivity-conjecture/tor-module.md)
- [Multigraded Betti number](../multigraded-betti-numbers-after-residue-field-ba/multigraded-betti-number.md), in the exponent grading.
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Minimal graded resolution](../../graded-minimal-resolutions-and-betti-numbers/minimal-resolution.md), for the total grading.
- [Multigraded free resolution](../multigraded-free-modules-and-graded-free-resolut/multigraded-free-resolution.md)
- [Degree-zero homomorphisms of multigraded modules](../multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md)
- [The signed intersection sequence](signed-intersection-sequence.md)
- [Betti splitting of a monomial ideal](betti-splitting.md)
- [Homological mapping cone of a chain map](homological-cone.md)
- [Base change of a resolution to the residue field](../multigraded-betti-numbers-after-residue-field-ba/base-changed-complex.md)

## Proof depends on

- [The Tor sequence in each internal degree](tor-sequence-in-each-degree.md)
- [The first nonzero inclusion map lowers a Betti number](first-nonzero-tor-map.md)
- [Alternating dimensions in a finite exact sequence](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/alternating-rank-sum-of-a-finite-exact-sequence/cancellation-of-dimensions-along-an-exact-sequen.md)
- [Rank of a product of two finite free modules](rank-of-a-binary-product.md)
- [The cone of the signed inclusion resolves the sum](cone-resolves-the-sum.md)
- [Counts of degree shifts](../../graded-minimal-resolutions-and-betti-numbers/betti.md), for the total grading.
- [Base change of a resolution to the residue field](../multigraded-betti-numbers-after-residue-field-ba/base-changed-complex.md)
- [Degree pieces of the base-changed resolution](../multigraded-betti-numbers-after-residue-field-ba/base-changed-degree-piece.md)
- [Tensoring a module with a quotient of its base ring](../../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/quotient-ring.md)
- [Multidegree decomposition of the base-changed resolution](../base-changed-degree-decomposition.md)
- [The base-changed differential preserves multidegree](../base-changed-differential-preserves-degr.md)
- [Finite bases give finite-dimensional multidegree pieces](../base-changed-degree-piece-finite.md)

## Expansion

In each grading compare the count of basis vectors in each cone term and internal degree with the corresponding homology dimension over $k$. Account for the ranks of both adjacent reduced differentials, including the zero outgoing map in homological degree zero. Check that agreement of every count is equivalent to the reduced-differential test.

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://arxiv.org/pdf/0807.2185v2), arXiv:0807.2185v2, §2, grading conventions on pp. 2–3, Proposition 2.1(a)–(c) and its proof on p. 3. The [v2 listing](https://arxiv.org/abs/0807.2185v2) dated 13 February 2009 reports acceptance for *Proceedings of the American Mathematical Society* (listing read 19 December 2026).
- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://doi.org/10.1090/S0002-9939-09-09929-8), *Proceedings of the American Mathematical Society* **137** (2009), no. 10, 3271–3282 (not read; unverified).
- Nour Chalhoub, [*Monomial ideals, multigraded resolutions and the subadditivity problem*](https://scholarworks.aub.edu.lb/bitstream/handle/10938/21675/t-6973.pdf?sequence=1&isAllowed=y), approved MSc thesis, American University of Beirut, April 2019, Definition 3.4 and the first equivalences in the proof of Lemma 3.9 (PDF pp. 20, 26–27), for the criterion on the underlying free resolution modulo the variable ideal; Definition 3.13 and §4.1, Definitions 4.1–4.3 (PDF pp. 30, 36), for the gradings.
