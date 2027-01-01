# The Tor sequence in each internal degree

Let $R=k[x_1,\ldots,x_n]$ over a field $k$. Grade $R$ by total degree or by exponent vectors, so $x_r$ has degree $1$ or the $r$th unit vector, respectively. Let $I,J,K$ be monomial ideals with $I=J+K$ and $G(I)=G(J)\sqcup G(K)$, where $G(L)$ is the minimal set of monomial generators of $L$.

Write $T_{i,j}(M)=\operatorname{Tor}_i^R(k,M)_j$ for internal degree $j$, with $k=R/(x_1,\ldots,x_n)$ and $T_{-1,j}(M)=0$. Set $A=J\cap K$ and $B_{i,j}=T_{i,j}(J)\oplus T_{i,j}(K)$. For each $i\geq0$ and $j$ the following segment is exact at its three interior terms:

$$
T_{i,j}(A)\xrightarrow{u_{i,j}} B_{i,j}\xrightarrow{v_{i,j}} T_{i,j}(I)
\xrightarrow{\delta_{i,j}} T_{i-1,j}(A)\xrightarrow{u_{i-1,j}} B_{i-1,j}.
$$

Here $u$ is induced by $f\mapsto(f,-f)$ and $v$ by addition. The connecting map is $\delta$, which lowers the homological index by one and preserves $j$. At $i=0$ the last two spaces are zero.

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
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [The signed intersection sequence](signed-intersection-sequence.md)

## Proof depends on

- [The signed intersection sequence](signed-intersection-sequence.md)
- [Base change of a resolution to the residue field](../multigraded-betti-numbers-after-residue-field-ba/base-changed-complex.md)
- [Degree pieces of the base-changed resolution](../multigraded-betti-numbers-after-residue-field-ba/base-changed-degree-piece.md)
- [Homology modules of a chain complex](../../../../CategoryTheory/homological-algebra/split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md)
- [Projective semimodules are flat](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/projective-semimodules-are-flat.md), for the projective terms of a graded free resolution of $k$.
- [Tensoring with a flat module preserves exactness](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md), applied to the signed sequence, including the zero end terms.
- [Short exact sequence of chain complexes](../../../../Algebra/modules/short-exact-sequence-chain-complexes.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)
- [Integer-graded module homomorphisms](../../../../Algebra/graded-structures/integer-graded-modules-and-degree-zero-homogeneo/hom-struct.md), for restriction to an integer degree.
- [Degree-zero homomorphisms of multigraded modules](../multigraded-free-modules-and-graded-free-resolut/is-degree-zero.md), for restriction to an exponent vector.
- Restriction to one degree: use the direct-sum decompositions to take the degree-$j$ component of a preimage (Francisco, Hà and Van Tuyl, proof of Theorem 2.3, p. 4, for the restriction in this case).

## Expansion

Tensor the signed sequence termwise with a graded free resolution of $k$. Check the short exact sequence of complexes and the identification of the middle homology with the direct sum of the two Tor modules. Use the long exact homology sequence, extending by zero below index zero. Check that the connecting map preserves internal degree by lifting homogeneous cycles in their own degree. For exactness on an internal piece, project a preimage onto that piece, both for integer and for exponent degrees.

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://arxiv.org/pdf/0807.2185v2), arXiv:0807.2185v2, §2, Proposition 2.1, sequence (‡) and part (b), p. 3, for the maps, and the first long exact Tor display in the proof of Theorem 2.3, p. 4, for exactness in each degree of either grading. The [v2 listing](https://arxiv.org/abs/0807.2185v2) dated 13 February 2009 reports acceptance for *Proceedings of the American Mathematical Society* (listing read 19 December 2026).
- The Stacks Project Authors, *The Stacks Project*, Commutative Algebra, Graded rings, revision `c304430680067bbf297f5de395d173e0d2e42e3a`, for exactness of short exact sequences in each integer degree. For exponent degrees in this Tor sequence see the proof of Theorem 2.3 above (not read; unverified).
