# Tests for unit-additivity with one unit

Let $R$ be a commutative ring with $1\ne 0$, and let $U(R)$ be the set of its invertible elements. The following conditions are equivalent:

1. $R$ is unit-additive: the sum of two elements of $U(R)$ is either invertible or nilpotent.
2. For every $u\in U(R)$, the element $u+1$ is invertible or nilpotent.
3. For every $u\in U(R)$, the element $u-1$ is invertible or nilpotent.

If $R$ is reduced, meaning that $0$ is its only nilpotent element, a fourth equivalent condition is that $U(R)\cup\{0\}$ is a field under the operations of $R$. This field is called the **field of units** of $R$.

## Depends on

- [Unit-additive rings](unit-additive-rings.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Nilradical of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md) — reducedness means that the nilradical is zero.
- [Field](../../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md) — closure of the nilradical under negation and multiplication by ring elements.
- [Subring containing the identity](../../../../../Algebra/rings-and-fields/subring-with-identity.md) — the closure conditions for the inherited ring operations in the reduced case.

## Sources

- Neil Epstein, *Fundamental algebraic sets and locally unit-additive rings*, *Journal of Pure and Applied Algebra* **229** (2025), no. 11, article 108112; [arXiv:2502.20544v2](https://arxiv.org/abs/2502.20544v2), Proposition 3.3(1)–(4) and its proof, p. 7, drawing on work of Epstein and Shapiro.
