# An $n$-absorbing ideal contains the $n$th power of its radical

Let $R$ be a commutative ring with identity, $I$ an ideal, and $n$ a positive integer. The **$n$-absorbing** condition on $I$ is the following test on elements (Definition 1): for every $a_0,\ldots,a_n\in R$,

$$
\prod_{j=0}^{n}a_j\in I\quad\Longrightarrow\quad
\exists i\in\{0,\ldots,n\},\quad \prod_{j\ne i}a_j\in I.
$$

Write $\sqrt I=\{x\in R:x^k\in I\text{ for some integer }k\ge1\}$.

**Choi–Walker (Theorem 1 and Lemma 1).** If $I$ is $n$-absorbing, then

$$ (\sqrt I)^n\subseteq I. $$

This is an ordinary ideal power: for every choice of $x_1,\ldots,x_n\in\sqrt I$, one has $x_1\cdots x_n\in I$. Checking only $x^n$ for a single repeated element would not state the full conclusion.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and [Ideal of a ring](../../ideal.md) give the setting for the element test.
- [Radical of an ideal](../../products-and-powers-of-ideals/radical-of-ideal.md) specifies the allowable factors. Iterating the multiplication in [Sum, intersection and product of two ideals](../../operations-on-ideals/sum-intersection-product-of-ideals.md) generates $(\sqrt I)^n$ from their $n$-fold products.
- [An $n$-absorbing ideal](n-absorbing-ideal.md)

## Proof depends on

- Lemma 1 uses $R/I$ ([Quotient ring of a commutative ring by an ideal](../../quotient-ring.md)), where zero satisfies the same absorption test and the preimage of the [Nilradical of a commutative ring](../nilradical.md) is $\sqrt I$, so vanishing of the products downstairs puts their lifts in $I$ (p. 1).
- In the zero-ideal case with $n>1$, the individual $n$th powers of the chosen nilpotents vanish, giving a starting degree above $n(n-1)$; descending induction on total degree and then on the lexicographic order of the sorted exponents makes the matrix for a remaining monomial $g$ upper triangular with $g$ on its diagonal (pp. 4–6).
- Absorption in higher degrees (Lemma 2) forces each output of this matrix to have a zero coordinate if $g\ne0$, while Lemma 3 forces such an upper triangular matrix to have a zero diagonal entry, proving $g=0$ (pp. 1–3, 6).
- [Radical-product containment reduces to the zero ideal](absorbing-radical-quotient-reduction.md)
- [An upper triangular matrix with a zero coordinate in every output has a zero diagonal entry](triangular-zero-diagonal.md)
- [Unordered multidegree of a monomial](unordered-monomial-multidegree.md)

## Expansion

Prove the zero-ideal case of Theorem 1: if the zero ideal is $n$-absorbing, then every product of $n$ nilpotent elements is zero. Treat $n=1$ separately. For $n>1$, establish the individual $n$th-power vanishing of nilpotent elements and the implication from $n$-absorption to $k$-absorption for every $k\ge n$ (Lemma 2). For monomials in the $n$ chosen nilpotents, use individual-power vanishing to start above total degree $n(n-1)$, and descend to degree $n$ by total degree and then by lexicographic order of the unordered multidegrees. For a candidate nonzero monomial, show that the factor-transfer matrix is upper triangular with that monomial on its diagonal, and use higher-degree absorption to show that every output has a zero coordinate. Apply the triangular-matrix lemma to rule out the candidate.

For an arbitrary $n$-absorbing ideal $I$, justify that the zero ideal of $R/I$ is $n$-absorbing, and then apply the quotient reduction of Lemma 1 to obtain radical-product containment for $I$.

## Related results

- [The two radical shapes and their product containments](https://github.com/facebookresearch/atlas-lean/blob/97020e9029065a0bf615a274767f7567815f1e52/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/two-absorbing-ideals/radical-and-prime-products.md) treats two-absorbing ideals and distinguishes the possible minimal primes; the containment here holds for any positive $n$ for which $I$ passes the element test.
- [The absorption index of an extended ideal](https://github.com/facebookresearch/atlas-lean/blob/08c628dc3d70ff9615f766bdfe041118ec68fa09/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/absorption-indices-in-content-algebras/absorption-index-of-an-extended-ideal.md) compares the least such index before and after extension to a content algebra, rather than bounding a power of the radical.

## Sources

- Hyun Seung Choi and Andrew Walker, *The radical of an $n$-absorbing ideal*, *Journal of Commutative Algebra* **12** (2020), no. 2, 171–177. DOI `10.1216/jca.2020.12.171`; Zbl 1440.13009. Locators for [arXiv:1610.10077v1](https://arxiv.org/abs/1610.10077v1): abstract, Definition 1 and Lemma 1, p. 1; Lemma 2, pp. 1–2; Definitions 2–3 and Lemma 3, pp. 2–3; Definition 4, p. 4; Theorem 1 and proof, pp. 5–6.
