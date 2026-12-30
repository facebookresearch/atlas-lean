# A semidirect product for base-field polynomial permutations of the dual numbers

Let $k=\mathbb F_q$ be a finite field and $D=k[T]/(T^2)$. Put $\alpha=T\bmod T^2$. Each element of $D$ has a unique expression $a+b\alpha$ with $a,b\in k$. Write $[f]_B$ for the function obtained by evaluating a polynomial $f$ on a ring $B$. For $f\in k[X]$, Fact 2.8 gives

$$
f(a+b\alpha)=f(a)+bf'(a)\alpha,
$$

where $f'$ is the formal derivative. Here are the groups in the statement:

- $P(k)$ consists of the permutations of $k$ represented by polynomials in $k[X]$, with composition as its group operation. Over a finite field every permutation is so represented.
- $\mathcal F(k)^\times$ is the unit group of the ring of polynomial functions $k\to k$ with pointwise operations; its elements are all functions $U:k\to k^\times$, multiplied pointwise.
- $P(D)$ denotes the polynomial permutations of $D$ allowing coefficients in $D$. Its subgroup $P_k(D)$ consists only of the permutations represented by **base-field** polynomials $f\in k[X]$ (Definition 2.10).
- $\operatorname{Stab}_\alpha(k)$ consists of the elements of $P(D)$ that fix each $a\in k\subset D$ (Definition 4.1); fixing $k$ as a set is not enough.

**Al-Maktry, Theorem 4.9.** There are group isomorphisms

$$
P_k(D)\ \cong\ P(k)\ltimes_\theta\mathcal F(k)^\times
\ \cong\ P(k)\ltimes_\theta\operatorname{Stab}_\alpha(k).
$$

The first isomorphism takes $[f]_D$ to $(G,U)=([f]_k,[f']_k)$. Thus the pair acts on $D$ by $a+b\alpha\mapsto G(a)+bU(a)\alpha$. In the paper’s right-action convention $U^{\theta_G}=U\circ G$; applying the right-hand permutation first gives the pair multiplication

$$
(G_1,U_1)(G_2,U_2)=\bigl(G_1\circ G_2,\ (U_1\circ G_2)\cdot U_2\bigr).
$$

In the second product the action is transported by identifying $U$ with the stabilizer element $a+b\alpha\mapsto a+bU(a)\alpha$. Remark 4.10 credits Frisch and Kren with using the prime-field decomposition in their study of Sylow subgroups.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md) supplies the coefficient fields, where $q=p^n$ for a prime $p$ and $n\ge1$.
- [Quotient ring of a commutative ring by an ideal](../../ideals-and-ideal-operations/quotient-ring.md) gives the construction of $D$; reduction modulo $(T^2)$ retains the constant and linear coefficients.
- In a [Semidirect product of groups](../../../../GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/semidirect-product.md) the action determines multiplication; here the permutation coordinate is written first and the right action is precomposition, as in the displayed formula.
- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the polynomials over $k$ and over $D$ whose evaluations define $P(k)$, $P_k(D)$ and $P(D)$.
- [Permutation polynomial over a finite field](../../../../FieldTheory/finite-fields/polynomials-over-finite-fields/permutation-polynomials/is-permutation-polynomial.md) describes the polynomials over $k$ whose evaluation maps make up $P(k)$.
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md) supplies permutations with composition as the group operation, for $P(k)$, $P_k(D)$ and $P(D)$.
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) gives the units $k^\times$ and the unit group $\mathcal F(k)^\times$.
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md), intersected over all $a\in k$, gives $\operatorname{Stab}_\alpha(k)$.
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) is the relation the theorem asserts between the three groups.

## Proof depends on

- Lemma 3.2 and Proposition 3.4 use precomposition by a field permutation to act by automorphisms of the pointwise unit group, giving the multiplication on pairs.
- Proposition 3.9 embeds the base-field polynomial permutations into that group of pairs: expansion at $a+b\alpha$ recovers both components, and the formal chain rule gives the second component under composition.
- Remark 4.4 and Lemma 4.5 use finite-field interpolation to realize a prescribed permutation and a prescribed nonvanishing derivative function simultaneously by one polynomial, giving surjectivity.
- Theorem 4.7 gives the [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md) from the pointwise stabilizer to the unit-valued functions by reading off the multiplier of the infinitesimal coordinate.

## Expansion

Construct the value-and-derivative map on functions rather than on polynomial representatives, verify the pair multiplication, and construct an inverse by interpolation.

## Related results

- [The derivative test for a permutation of the dual numbers](https://github.com/facebookresearch/atlas-lean/blob/cde69529093e347f3588d7458aed4b4c71b898ff/graph/roadmap/RingTheory/commutative-rings/nilpotent-augmentations-of-dual-numbers/polynomial-maps-on-dual-numbers/permutation-test.md) allows dual-number coefficients; the group decomposed here restricts the coefficients to the field.
- [Pointwise stabilizers in several dual-number directions](https://github.com/facebookresearch/atlas-lean/blob/6bd2fb0a1b7084c97c8a87c3e48d9ecc624725a1/graph/roadmap/RingTheory/commutative-rings/nilpotent-augmentations-of-dual-numbers/pointwise-stabilizers-in-several-dual-number-directions.md) studies the pointwise stabilizer for more than one infinitesimal direction.

## Sources

- Amr Ali Al-Maktry, *On the group of unit-valued polynomial functions*, *Applicable Algebra in Engineering, Communication and Computing* **34** (2023), no. 3, 521–537. DOI: `10.1007/s00200-021-00510-x`. Locators for [arXiv:2010.00342v1](https://arxiv.org/pdf/2010.00342v1): polynomial and unit-valued functions, pp. 1–2; Fact 2.8 and Definition 2.10, p. 3; Lemma 3.2 and Proposition 3.4, pp. 4–5; Proposition 3.9 and Definition 4.1, p. 6; Remark 4.4 and Lemma 4.5, p. 7; Theorem 4.7, p. 8; Theorem 4.9 and Remark 4.10, pp. 8–9.
