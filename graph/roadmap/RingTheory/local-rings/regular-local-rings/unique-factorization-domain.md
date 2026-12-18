# Unique factorization domain

Let $R$ be a commutative [domain](../../../Algebra/rings-and-fields/domain.md). Two elements $x, y \in R$ are *associates* if $x = uy$ for some [unit](../../../GroupTheory/semigroups-and-monoids/ring-unit.md) $u$ of $R$. The domain $R$ is a *unique factorization domain* if every nonzero element $x \in R$ that is not a unit is a product $x = a_1 \cdots a_m$ of [irreducible elements](../../../Algebra/divisibility-and-gcd/irreducible-elements.md) of $R$, and any two such products $x = a_1 \cdots a_m = b_1 \cdots b_n$ have $m = n$ and admit a permutation $\sigma$ of $\{1, \dots, n\}$ such that $a_i$ and $b_{\sigma(i)}$ are associates for every $i$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.120 (Factorization), Definitions 10.120.1 and 10.120.4, <https://stacks.math.columbia.edu/tag/034O>.
