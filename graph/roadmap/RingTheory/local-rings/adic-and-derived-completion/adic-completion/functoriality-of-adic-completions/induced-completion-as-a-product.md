# The induced completion is a product of groups of order $p$

Let $p$ be a prime. In the direct sums

$$
A=\bigoplus_{n\ge 1}\mathbb Z/p\mathbb Z,\qquad
B=\bigoplus_{n\ge 1}\mathbb Z/p^n\mathbb Z,
$$

let $i:A\to B$ send the generator $1$ in summand $n$ to $p^{n-1}$ in the corresponding summand. Put $F_m=i^{-1}(p^mB)$ for $m\ge 0$.

There is an isomorphism of abelian groups

$$
\prod_{n\ge 1}\mathbb Z/p\mathbb Z
\longrightarrow A_F=\varprojlim_{m\ge 0} A/F_m
$$

that sends a sequence $(a_n)_{n\ge 1}$ to the family whose term at $m$ is the class of $(a_1,\ldots,a_m,0,0,\ldots)$ modulo $F_m$. At $m=0$ this is the class of the zero sequence.

## Depends on

- [The completion of a sum of cyclic groups for the induced filtration](induced-completion-of-cyclic-summands.md)
- [Products of semimodules — definition](../../../../../Algebra/modules/products-of-semimodules/statement.md)
- [Semilinear equivalences — definition](../../../../../Algebra/modules/semilinear-equivalences/statement.md)
- [Extending finite coordinate data by zero](../../../../../SetTheory/finitely-supported-functions/extending-finite-coordinate-data-by-zero/the-construction-in-detail.md)

## Proof depends on

- [The external direct sum — definition](../../../../../Algebra/graded-structures/the-external-direct-sum/statement.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)
- [First isomorphism theorem for modules](../../../../../Algebra/modules/first-isomorphism-theorem-modules.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, solution to Exercise (22.19)(1)–(3), p. 235 (not read; unverified).
