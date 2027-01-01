# Betti splitting of a monomial ideal

Let $R=k[x_1,\ldots,x_n]$ over a field $k$. Grade $R$ by total degree or by exponent vectors, so $x_r$ has degree $1$ or the $r$th unit vector, respectively. Let $I,J,K$ be monomial ideals with $I=J+K$ and $G(I)=G(J)\sqcup G(K)$, where $G(L)$ is the minimal set of monomial generators of $L$.

Write $T_{i,j}(M)=\operatorname{Tor}_i^R(k,M)_j$ for internal degree $j$, with $k=R/(x_1,\ldots,x_n)$ and $T_{-1,j}(M)=0$. Set $\beta_{i,j}(M)=\dim_k T_{i,j}(M)$. The sum is a **Betti splitting** if, for all $i\geq 0$ and all $j$,

$$
\beta_{i,j}(I)=\beta_{i,j}(J)+\beta_{i,j}(K)+\beta_{i-1,j}(J\cap K).
$$

These Betti numbers are for the ideals as modules, not the quotient rings.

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

## Proof depends on

None; this is a definition.

## Sources

- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://arxiv.org/pdf/0807.2185v2), arXiv:0807.2185v2, §1, formula (⋆) and the definition of the Betti numbers on p. 1, Definition 1.1 on p. 2 and the two grading conventions in §2, pp. 2–3. The [v2 listing](https://arxiv.org/abs/0807.2185v2) dated 13 February 2009 reports acceptance for *Proceedings of the American Mathematical Society* (listing read 19 December 2026).
- Adam Van Tuyl, [*A Beginner’s Guide to Edge and Cover Ideals*](https://ms.mcmaster.ca/~vantuyl/papers/MONICA_Lectures.pdf), MONICA lecture notes, submitted version of 13 February 2012, §2.1, pp. 16–17, Definition 2.15 for the total grading.
- Christopher A. Francisco, Huy Tài Hà and Adam Van Tuyl, [*Splittings of monomial ideals*](https://doi.org/10.1090/S0002-9939-09-09929-8), *Proceedings of the American Mathematical Society* **137** (2009), no. 10, 3271–3282 (not read; unverified).
