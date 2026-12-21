# Partition of the Erdős sum by least prime factor

For every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$, the slices $A_p$ of $A$ by least prime factor partition $A$, and the Erdős sum $f(A)$ is the sum of the Erdős sums of the slices.

Let $A \subseteq \mathbb{Z}_{\ge 2}$ be a [primitive set](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md), let $\mathbb{P}$ be the set of prime numbers, and for each prime $p$ let $A_p = \{a \in A : p(a) = p\}$ be the slice of $A$ whose elements have least prime factor $p$. Then the sets $A_p$, $p \in \mathbb{P}$, are pairwise disjoint with union $A$, and

$$
f(A) = \sum_{p \in \mathbb{P}} f(A_p) \in [0, \infty],
$$

where $f$ is the [Erdős sum](erdos-primitive-set-sum.md) $f(B) = \sum_{b \in B} \frac{1}{b \log b}$.

## Depends on

- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)
- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)

## Proof depends on

None.

## Sources

- P. Erdős, *Note on sequences of integers no one of which is divisible by any other*, [J. London Math. Soc. (1) 10 (1935), 126–128](https://doi.org/10.1112/jlms/s1-10.1.126).
- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Section 1, pp. 2–4.
