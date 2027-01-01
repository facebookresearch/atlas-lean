# Comparable term-order and weight initial spaces are equal

**Lemma (Bruns–Conca, Proposition 3.10(b)).** Let $K$ be a field, let $V$ be a $K$-linear subspace of $K[x_1,\ldots,x_n]$, let $\tau$ be a monomial order, and let $a=(a_1,\ldots,a_n)$ be a positive integral weight vector. Write $\operatorname{in}_\tau(V)$ for the $K$-span of the $\tau$-leading monomials of the nonzero polynomials in $V$. Write $\operatorname{in}_a(V)$ for the $K$-span of their top-weight forms: in each nonzero polynomial retain, with their coefficients, all terms for which the monomial weight $\sum_{i=1}^n a_i u_i$ is largest, where $u_i$ is the exponent of $x_i$. If either of these two subspaces is contained in the other, they are equal.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Submodule](../../../../Algebra/modules/submodule.md), for linear subspaces over $K$.
- [Monomial order](../monomial-order.md)

## Proof depends on

- [Initial spaces under weight refinement](initial-spaces-under-weight-refinement.md)

Apply $\operatorname{in}_\tau$ to the assumed inclusion. On the term-order side this leaves the monomial span unchanged; on the weight side it gives $\operatorname{in}_{\tau_a}(V)$, where $\tau_a$ compares weight first and breaks ties by $\tau$. Proposition 3.4(i) makes the resulting inclusion an equality because both term-order initials come from $V$. Thus the two nested subspaces in the hypothesis have the same $\tau$-initial space, and Proposition 3.4(h) gives their equality.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §3, Proposition 3.10(b) and its proof (pp. 21–22), and Proposition 3.4(h)–(i) (pp. 17–18). Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
