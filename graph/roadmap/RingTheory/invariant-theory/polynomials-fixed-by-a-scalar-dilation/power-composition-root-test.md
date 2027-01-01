# A root test for irreducible power compositions

Let $q$ be a prime power, let $a\in\mathbb F_q^\times\setminus\{1\}$ have multiplicative order $k$, and let $m\ge 1$ be an integer. Let $F\in\mathbb F_q[X]$ be monic irreducible of degree $m$, and let $\alpha$ be any root of $F$ in $K=\mathbb F_{q^m}$. Write $Q=q^m$. Then $F(X^k)$ is irreducible over $\mathbb F_q$ if and only if $\alpha\ne 0$ and $\alpha^{(Q-1)/k}$ has multiplicative order $k$ in $K^\times$. The exponent is integral because $k\mid q-1$ and $q-1\mid Q-1$.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)

## Proof depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md), for the finite extensions inside an algebraic closure and their description by the roots of Frobenius polynomials.

## Proof

If $\alpha=0$, irreducibility and monicity force $F(X)=X$, and $X^k$ is reducible since $k>1$. Otherwise choose $\beta$ in an algebraic closure of $K$ with $\beta^k=\alpha$. Since $F$ is the minimal polynomial of $\alpha$, one has $K=\mathbb F_q(\alpha)\subseteq\mathbb F_q(\beta)$. Thus $F(X^k)$, a monic polynomial of degree $mk$ vanishing at $\beta$, is irreducible exactly when $[K(\beta):K]=k$: the minimal polynomial of $\beta$ over $\mathbb F_q$ divides $F(X^k)$ and has degree $m[K(\beta):K]$.

Put $c=\alpha^{(Q-1)/k}\in K^\times$. Then $\beta^Q=c\beta$, and since $c^Q=c$, iteration gives $\beta^{Q^j}=c^j\beta$ for every positive integer $j$. The least such $j$ with $\beta^{Q^j}=\beta$ is $[K(\beta):K]$: an extension of degree $r=[K(\beta):K]$ has $Q^r$ elements, while if $\beta^{Q^j}=\beta$ then $\beta$ lies in the field of $Q^j$ elements and $r\mid j$. As $\beta\ne 0$, the least such $j$ is also the order of $c$. This proves the test.

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*](https://doi.org/10.1016/j.jpaa.2017.06.008) (2018), read as [arXiv:1608.03915v2](https://arxiv.org/pdf/1608.03915v2) (2016), §3.1, p. 6, the paragraph introducing $L(n,k)$ immediately before Theorem 4. Reis specifies the composition problem there; the root test is derived above rather than quoted from the paper.
