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
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Monomial ideals in a polynomial ring](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/monomial-ideal.md)
- [The unique irredundant monomial generating set](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/minimal-generators.md)
- [Sum, intersection and product of two ideals](../../../commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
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
- [Homology modules of a chain complex](../../../../CategoryTheory/homological-algebra/classes-of-concrete-module-cycles/homology-of-chain-complex.md)

## Expansion

Construct the connecting map for the signed sequence after applying a free resolution of $k$ by tensor product. The remaining steps are the long exact homology sequence, additivity on the two summands and exactness after restriction to each internal degree.

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://arxiv.org/pdf/0807.2185v1), arXiv:0807.2185v1, §2, Proposition 2.1(b) and its proof on p. 3, and the displayed long exact sequence in the proof of Theorem 2.3 on p. 4.
