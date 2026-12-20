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

## Expansion

Break the proof into: (1) splitting any primitive set $A \subset [x, \infty)$ into primes $A \cap \mathbb{P}$ (whose contribution $\sum_{p \ge x} \frac{1}{p \log p} = O(1/\log x) \to 0$ vanishes as $x \to \infty$) and composite elements $A \setminus \mathbb{P}$; (2) applying Lichtman's refined rough-multiple density bound (Proposition 3.3, saving $\sqrt{v}$ on elements with $P^+(a)^{1 + v} > a$) uniformly across all $a \in A \setminus \mathbb{P}$ as $x \to \infty$; and (3) evaluating the resulting Stieltjes integral $\int_0^1 \frac{d(\sqrt{v})}{1 + v} = \int_0^1 \frac{dv}{2\sqrt{v}(1 + v)} = \frac{\pi}{4}$ against the asymptotic Mertens product factor $e^\gamma(1 + o(1))$ to yield the upper limit $\frac{e^\gamma \pi}{4}$.

## Sources

- J. D. Lichtman, *A proof of the Erdős primitive set conjecture*, [Forum of Mathematics, Pi 11 (2023), e18, 1–21](https://doi.org/10.1017/fmp.2023.16), Theorem 1.5 and Section 4.1, pp. 4 and 13.
