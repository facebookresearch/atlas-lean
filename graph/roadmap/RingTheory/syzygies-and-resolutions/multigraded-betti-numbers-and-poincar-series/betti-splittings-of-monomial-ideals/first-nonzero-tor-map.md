# The first nonzero inclusion map lowers a Betti number

Let $R=k[x_1,\ldots,x_n]$ over a field $k$. Grade $R$ by total degree or by exponent vectors, so $x_r$ has degree $1$ or the $r$th unit vector, respectively. Let $I,J,K$ be monomial ideals with $I=J+K$ and $G(I)=G(J)\sqcup G(K)$, where $G(L)$ is the minimal set of monomial generators of $L$.

Write $T_{i,j}(M)=\operatorname{Tor}_i^R(k,M)_j$ for internal degree $j$, with $k=R/(x_1,\ldots,x_n)$ and $T_{-1,j}(M)=0$. Put $A=J\cap K$, $\beta_{i,j}(M)=\dim_k T_{i,j}(M)$ and let $u_{i,j}:T_{i,j}(A)\to T_{i,j}(J)\oplus T_{i,j}(K)$ be induced by $f\mapsto(f,-f)$.

Suppose $i$ is the smallest nonnegative homological index with $u_{i,j}\ne 0$ in some internal degree, and fix such a $j$. Then

$$
\beta_{i,j}(I)=\beta_{i,j}(J)+\beta_{i,j}(K)+\beta_{i-1,j}(A)-\dim_k\operatorname{im}u_{i,j}.
$$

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
- [The signed intersection sequence](signed-intersection-sequence.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [The Tor sequence in each internal degree](tor-sequence-in-each-degree.md)
- [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md)
- [Alternating dimensions in a finite exact sequence](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/alternating-rank-sum-of-a-finite-exact-sequence/cancellation-of-dimensions-along-an-exact-sequen.md)
- [Rank of a product of two finite free modules](rank-of-a-binary-product.md)

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://arxiv.org/pdf/0807.2185v2), arXiv:0807.2185v2, §2, proof of Proposition 2.1, (a) ⇔ (b), second direction on p. 3, including the image term in the dimension formula. The [v2 listing](https://arxiv.org/abs/0807.2185v2) dated 13 February 2009 reports acceptance for *Proceedings of the American Mathematical Society* (listing read 19 December 2026).
