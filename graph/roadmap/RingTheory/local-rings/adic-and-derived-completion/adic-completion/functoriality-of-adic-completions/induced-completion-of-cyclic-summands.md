# The completion of a sum of cyclic groups for the induced filtration

Let $p$ be a prime and form the abelian groups

$$
A=\bigoplus_{n\ge 1}\mathbb Z/p\mathbb Z,\qquad
B=\bigoplus_{n\ge 1}\mathbb Z/p^n\mathbb Z.
$$

Let $i:A\to B$ act in coordinate $n$ by sending the class of an integer $a$ modulo $p$ to the class of $p^{n-1}a$ modulo $p^n$. For each integer $m\ge 0$ put $F_m=i^{-1}(p^mB)$, so $F_0=A$.

The completion of $A$ for the filtration induced by $i$ is the group

$$
A_F=\varprojlim_{m\ge 0} A/F_m.
$$

Its elements are families $(x_m)_{m\ge 0}$ with $x_m\in A/F_m$ such that the quotient map $A/F_m\to A/F_k$ takes $x_m$ to $x_k$ whenever $0\le k\le m$. Addition is coordinatewise.

## Depends on

- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md)
- [Quotient ring of a commutative ring by an ideal](../../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The external direct sum — definition](../../../../../Algebra/graded-structures/the-external-direct-sum/statement.md)
- [Module over a semiring](../../../../../Algebra/modules/module.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)
- [Ideal filtrations and the adic filtration](../artin-rees-and-krull-intersection/ideal-filtration.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Dependent functions with finite support](../../../../../SetTheory/finitely-supported-functions/dependent-functions-with-finite-support/the-construction-in-detail.md)
- [Quotient module](../../../../../Algebra/modules/quotient-module.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (4.15), Exercise (22.19)(1)–(3), pp. 134–135, and solution p. 235 (not read; unverified).
