# Lichtman's theorem that every odd prime is Erdős strong

Every odd prime $p > 2$ is Erdős strong: for every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$, the slice $A_p = \{a \in A : p(a) = p\}$ satisfies $f(A_p) \le \frac{1}{p \log p}$.

For every primitive set $A \subseteq \mathbb{Z}_{\ge 2}$ and every odd prime $p > 2$,

$$
f(A_p) = \sum_{\substack{a \in A \\ p(a) = p}} \frac{1}{a \log a} \le \frac{1}{p \log p} = f(\{p\}),
$$

where $p(a)$ denotes the least prime factor of $a$. Together with a dedicated analysis of the slice $A_2$ (whether $p = 2$ itself is Erdős strong remains open), this local inequality is the core structural step in Lichtman's proof of the [Erdős primitive set conjecture](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/primes-maximize-erdos-sum-holds.md) $f(A) \le f(\mathbb{P})$.

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)

## Proof depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)
- [Erdős and Lichtman–Pomerance universal upper bound on $f(A)$](erdos-universal-primitive-set-bound.md)
- [Explicit bounds for the Mertens product $\prod_{p \le x} (1 - 1/p)$](../prime-number-theorem/explicit-bounds-for-the-prime-counting-function/prod-one-sub-inv-prime-bounds.md)

## Expansion

Break the proof into: (1) proving the self-similar disjointness lemma (Lichtman 2023, Lemma 3.1): for a primitive set $A$ and composite $a \in A$, the shifted rough-multiple sets $L_{ac}$ remain pairwise disjoint for all integers $c$ whose prime factors lie between $P_2(a)$ (the second-largest prime factor of $a$) and $P_2(a)^{1/\sqrt{v}}$; (2) deducing Proposition 3.3 of Lichtman (2023), showing that if $P^+(a)^{1 + v} > a$ uniformly on a subset of $A$ with $0 < v < 1$, then the rough-multiple density sum is bounded by $\sqrt{v}$ (rather than $1$); (3) integrating by parts against the weight $\frac{\log P^+(a)}{\log a} \ge \frac{1}{1 + v}$ to save the factor $\int_0^1 \frac{dv}{2\sqrt{v}(1 + v)} = \frac{\pi}{4}$ on composite elements of $A_p$; and (4) verifying the explicit Mertens product inequalities for small odd primes so that $e^\gamma \frac{\pi}{4} \prod_{q < p}(1 - 1/q) \log p < 1$ holds for every odd prime $p > 2$.

## Sources

- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Theorem 1.3 and Sections 3–4.
