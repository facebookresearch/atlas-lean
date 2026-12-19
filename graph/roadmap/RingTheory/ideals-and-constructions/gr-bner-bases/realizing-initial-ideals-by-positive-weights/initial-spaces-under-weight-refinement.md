# Initial spaces under weight refinement

**Lemma (Bruns–Conca, Proposition 3.10(a)).** Let $K$ be a field, let $R=K[x_1,\ldots,x_n]$, and let $V$ be a $K$-linear subspace of $R$. Fix a monomial order $\tau$ and a positive integral weight vector $a=(a_1,\ldots,a_n)$. Give the monomial $x_1^{u_1}\cdots x_n^{u_n}$ weight $\sum_{i=1}^n a_i u_i$. Let $\tau_a$ be the monomial order that compares these weights first, with larger weight giving the larger monomial, and uses $\tau$ to break ties.

For a subspace $W$ of $R$ and a monomial order $\sigma$, write $\operatorname{in}_\sigma(W)$ for the $K$-span of the leading monomials of the nonzero elements of $W$. Write $\operatorname{in}_a(W)$ for the $K$-span of their top-weight forms, retaining all terms of maximum weight with their coefficients. Then

$$\operatorname{in}_{\tau_a}(V)=\operatorname{in}_{\tau_a}(\operatorname{in}_a(V))=\operatorname{in}_\tau(\operatorname{in}_a(V)).$$

The leading monomial of a nonzero polynomial for $\tau_a$ is the $\tau$-leading monomial of its top-weight form. Conversely, a leading monomial of an element of $\operatorname{in}_a(V)$ leads one of its weight-homogeneous components. Each nonzero such component is itself the top-weight form of some element of $V$.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md), for linear subspaces over $K$.
- [Monomial order](../monomial-order.md)

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §3, weight initial spaces (p. 19), weight refinement (p. 21), and Proposition 3.10(a) and its proof (pp. 21–22). Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
