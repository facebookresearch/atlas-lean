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
- [Disjointness of shifted rough-multiple sets](lichtman-shifted-multiples-disjoint.md)
- [Relative rough-multiple density for large largest prime factors](lichtman-rough-multiple-density-bound.md)

## Expansion

Lemma 3.1 gives shifted disjointness under the uniform largest-factor hypothesis. Proposition 3.3 gives the relative bound $\sqrt v\,r_q\,d(L_n)$ for the finite slice $A\cap L_n$. To derive the density estimate, use the natural-density product formula for each $L_a$, sum the disjoint shifted densities, and evaluate the reciprocal sum over the allowed multipliers by the Euler product in equation (16). Supply the Mertens envelope comparison from Lemma 2.4, including the case $q=2$ with $P(a/P(a))=2$, where the upper envelope at $2$ equals $\mu_2$.

For the weighted estimate, use Lemma 2.5 to pass from rough-multiple densities to Erdős sums on intervals of the largest-factor exponent. Apply the summation-by-parts inequality of Lemma 4.1 to the cumulative density bounds and pass to the integral $\int_0^1 \frac{dv}{2\sqrt v(1+v)}=\pi/4$. This gives Proposition 4.2 with coefficient $(\pi/4)e^\gamma M_q/m_q^2$; extend the finite-slice estimate by monotone limits.

For an odd prime $p\notin A$, verify the coefficient $b_p=(\pi/4)(M_p/m_p^2)\mu_p<1$ used in Corollary 4.3, checking $p=3,5,7$ separately and applying the uniform envelope bound for $p>7$. This also gives the weaker product comparison $(\pi/4)\mu_p<1$, since Mertens’ limit gives $m_p\le1\le M_p$. If $p\in A$, primitivity gives $A_p=\{p\}$; the argument makes no claim that $2$ is Erdős strong.

## Sources

- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Theorem 1.3 and Sections 3–4.
