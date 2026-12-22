# Coefficients of a Hurwitz product with a shifted factor

**Lemma (Keigher and Srinivasan, §2, proof of Proposition 2.2, arXiv v1 p. 4).** Let $A$ be a commutative ring with identity, and let $H(A)$ be its Hurwitz series ring with product $\star$. For $a,b\in H(A)$, write $a_j$ and $b_j$ for their degree-$j$ coefficients. Let $D$ be the left shift, given by $(Db)_j=b_{j+1}$, and let $D^r$ denote its $r$-fold iterate, with $D^0$ the identity. For all nonnegative integers $n$ and $r$,

$$
(a\star D^r b)_n=\sum_{j=0}^n\binom{n}{j}a_j b_{n-j+r}.
$$

**Proof.** In the degree-$n$ Hurwitz product formula, the summand at index $j$ uses the degree-$(n-j)$ coefficient of the second factor. For $D^r b$, that coefficient is $b_{n-j+r}$, since each shift advances the coefficient index by one.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [The Hurwitz series algebra on sequences](the-sequence-algebra.md)

## Proof depends on

- [Coefficients of the binomial product](../../../Algebra/polynomials/binomial-convolutions-of-rational-power-series/coeff-binomial-product.md)

## Sources

- W. F. Keigher and V. R. Srinivasan, [*Linear Differential Equations and Hurwitz Series*](https://arxiv.org/pdf/1103.0170v1), *Banach Center Publications* **94** (2011), 205–213, DOI `10.4064/bc94-0-13`. Locators in arXiv:1103.0170v1: §1, pp. 1–2, for the Hurwitz product and left shift; §2, p. 4, proof of Proposition 2.2, for the coefficient calculation with the iterated shift.
