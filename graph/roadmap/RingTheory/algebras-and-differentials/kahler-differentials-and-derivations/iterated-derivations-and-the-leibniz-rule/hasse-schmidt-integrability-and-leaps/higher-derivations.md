# Hasse–Schmidt derivations of a commutative algebra

Let $k$ be a commutative ring with identity and let $A$ be a commutative $k$-algebra with identity and unital structure map $\eta:k\to A$. Let $m$ be a positive integer or $\infty$. Write $I_m=\{0,\ldots,m\}$ when $m$ is finite and $I_\infty=\mathbb{N}_0$, the set of nonnegative integers.

A **Hasse–Schmidt derivation of $A$ over $k$ of length $m$** is a family $D=(D_i)_{i\in I_m}$ of $k$-linear maps $D_i:A\to A$ such that $D_0=\mathrm{id}_A$ and, for every $n\in I_m$ and all $a,b\in A$,

$$D_n(ab)=\sum_{\substack{i,j\in I_m\\i+j=n}}D_i(a)D_j(b).$$

Here $k$-linearity means that each $D_i$ is additive and satisfies $D_i(\eta(c)a)=\eta(c)D_i(a)$ for every $c\in k$ and $a\in A$. Even at infinite length the sum for each fixed $n$ is finite. Write $\mathrm{HS}_k(A;m)$ for the set of these families and $\mathrm{HS}_k(A)$ for the set at infinite length.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md).
- [Finitely generated algebra](../../../generators-and-presentations-of-algebras/finitely-generated-algebra.md), for the algebra structure over the base ring only; no finite generation is assumed.
- [Linear map](../../../../../Algebra/modules/linear-map.md).

## Expansion

At index one the two summands give $D_1(ab)=aD_1(b)+D_1(a)b$, so $D_1$ is an ordinary $k$-derivation. The definition does not require the higher coefficient maps to be iterates of $D_1$.

## Related results

- [Hasse differentiation of order $k$](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md), for a specific family on a polynomial ring.
- [The product rule for Hasse differentiation](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/product-rule.md), for that family's coefficientwise product identity.
- [Leibniz rule for iterated derivations](../iterated-leibniz-rule/iterate-mul.md), for iterates of an ordinary derivation.

## Sources

- María de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (2019), §1, Definition 1.1 and the discussion immediately following it, p. 2. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
