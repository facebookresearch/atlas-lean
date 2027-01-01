# Lichtman's upper bound for tail sums of primitive sets

For primitive sets supported on $[x, \infty)$, the limiting supremum of the Erdős sum satisfies $\limsup_{x \to \infty} \sup_{A \subset [x, \infty)} f(A) \le \frac{e^\gamma \pi}{4} \approx 1.399$, strictly improving the universal Mertens bound $e^\gamma$.

Taking the supremum over all primitive sets $A \subseteq \mathbb{Z} \cap [x, \infty)$,

$$
\limsup_{x \to \infty} \sup_{\substack{A \subset [x, \infty) \\ A \text{ primitive}}} f(A) \le \frac{e^\gamma \pi}{4},
$$

where $\gamma$ is the Euler–Mascheroni constant ($e^\gamma \pi / 4 \approx 1.39885 < f(\mathbb{P}) \approx 1.63662$). Since the sets $\mathbb{N}_k = \{n \ge 2 : \Omega(n) = k\} \subset [2^k, \infty)$ satisfy $f(\mathbb{N}_k) = 1 + O_\varepsilon(k^{\varepsilon - 1/2}) \to 1$ as $k \to \infty$ (Lichtman 2023, Section 1, equation (3), p. 3), the limiting supremum lies in $[1, \frac{e^\gamma \pi}{4}]$, bearing on the Erdős–Sárközy–Szemerédi conjecture (Lichtman 2023, Conjecture 1.4; see [Asymptotic primitive set bound](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/conjecture.md) and [Erdős Problem 1196 on primitive sets](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/conjecture-holds.md)).

## Depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)

## Proof depends on

- [Primitive set in a commutative monoid](../../additive-number-theory/primitive-sets-and-multiplicative-conditions/primitive-sets/is-primitive.md)
- [Erdős primitive-set sum $f(A)$ and prime-factor partition](erdos-primitive-set-sum.md)
- [Erdős and Lichtman–Pomerance universal upper bound on $f(A)$](erdos-universal-primitive-set-bound.md)
- [Lichtman's theorem that every odd prime is Erdős strong](lichtman-erdos-strong-odd-primes.md)
- [Disjointness of Lichtman's $L$-multiples for primitive sets](lichtman-l-multiples-disjoint.md)
- [Lichtman's local Erdős-sum bound for an excluded $L$-divisor](lichtman-local-erdos-sum-density-bound.md)
- [Lichtman's refined local Erdős-sum bound above a prime-factor cutoff](lichtman-refined-local-erdos-sum-bound.md)
- [Vanishing $L$-multiple density mass of smooth prime-factor layers](lichtman-smooth-prefix-density-vanishes.md)

## Expansion


Follow Lichtman's Section 4.1 (p. 13): choose the largest-prime-factor cutoff $y$ first, then the layer index $k$, then the tail threshold $x$. The contribution from elements with at most $k$ prime factors tends to zero as $x$ grows, since each of those finitely many layers has a convergent Erdős sum. Group each remaining element by the product $n$ of its $k$ smallest prime factors, counted with multiplicity. This $n$ is a proper divisor outside $A$, and the element belongs to $A\cap L_n$. Equation (26) makes the sum of $d(L_n)$ for $P(n)\le y$ small, so the basic local bound suffices there. For $P(n)>y$, use Lichtman's refined local estimate (25), which follows from Proposition 4.2; disjointness of the $L_n$ in the $k$th layer bounds their total density mass by $1$. The remaining proof steps are to isolate the prefix partition and the low-layer truncation, and to show how Proposition 4.2 yields equation (25).

## Sources

- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Theorem 1.5 and Section 4.1, pp. 4 and 13.
