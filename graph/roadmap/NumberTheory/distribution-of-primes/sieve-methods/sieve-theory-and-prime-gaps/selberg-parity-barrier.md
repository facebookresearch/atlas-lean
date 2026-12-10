# Selberg's parity barrier for combinatorial and upper-bound sieves

The Liouville-weighted sequences $a_n^{\pm} = 1 \pm \lambda(n)$ have disjoint parity supports ($a_n^+$ vanishes on all primes while $a_n^-$ is supported on integers with oddly many prime factors) yet share the identical congruence main term $x/d$ up to level $D = x^{1 - \varepsilon}$, obstructing pure congruence sieves from isolating primes.

Let $\lambda(n) = (-1)^{\Omega(n)}$ be the Liouville function, where $\Omega(n)$ counts prime factors of $n \ge 1$ with multiplicity, and define two nonnegative sequences on $\mathbb{Z}_{\ge 1}$ by

$$
a_n^+ := 1 + \lambda(n) = \begin{cases} 2 & \text{if } \Omega(n) \text{ is even}, \\ 0 & \text{if } \Omega(n) \text{ is odd}, \end{cases}
\qquad
a_n^- := 1 - \lambda(n) = \begin{cases} 0 & \text{if } \Omega(n) \text{ is even}, \\ 2 & \text{if } \Omega(n) \text{ is odd}. \end{cases}
$$

Then:

1. **Exact parity separation**: For every prime $p$, $a_p^+ = 0$ and $a_p^- = 2$; more generally, for any $z \ge 2$ and $x < z^3$, every $n \in (z, x]$ coprime to $P(z) = \prod_{p < z} p$ is either prime ($\Omega(n) = 1$, where $a_n^+ = 0$) or a product of two primes ($\Omega(n) = 2$, where $a_n^- = 0$).

2. **Indistinguishable congruence distributions**: For every fixed $\varepsilon \in (0, 1)$ and every $A > 0$, there exists $C_{\varepsilon, A} > 0$ such that for all $x \ge 2$ and all $1 \le d \le x^{1 - \varepsilon}$,

$$
\left|\sum_{\substack{n \le x \\ d \mid n}} a_n^{\pm} - \frac{x}{d}\right| \le C_{\varepsilon, A}\, \frac{x}{d\,(\log x)^A},
$$

and at sifting threshold $z = x^{1/2}$ (with $P(z) = \prod_{p < z} p$), the weighted sifted sums $S(\mathcal{A}^\pm, z) := \sum_{n \le x,\, \gcd(n, P(z)) = 1} a_n^\pm$ satisfy

$$
S(\mathcal{A}^+, x^{1/2}) \le 4 = o\!\left(\frac{x}{\log x}\right),
\qquad
S(\mathcal{A}^-, x^{1/2}) = 2\pi(x) + O\!\left(x^{1/2}\right) \sim \frac{2x}{\log x} \qquad (x \to \infty)
$$

(with $S(\mathcal{A}^+, x^{1/2}) = a_1^+ = 2$ unless $x = p^2$ for a prime $p$, in which case $n = p^2$ also survives and $S(\mathcal{A}^+, x^{1/2}) = a_1^+ + a_{p^2}^+ = 4$), even though both sequences satisfy the same linear-sieve congruence axioms with $g(d) = 1/d$ up to every level $D \le x^{1 - \varepsilon}$.

Consequently, for any fixed $\varepsilon \in (0, 1)$, any bounded linear-sieve lower-bound weight $\lambda_d^-$ ($|\lambda_d^-| \le 1$, supported on $d \mid P(z)$, $d < D \le x^{1 - \varepsilon}$ with $D \le z^{2 - \varepsilon}$) satisfying $(\lambda^- * 1)(n) \le \mathbf{1}_{n = 1}$ obeys $\sum_{d \mid P(z)} \lambda_d^- / d \le o(V(z))$ as $x \to \infty$ (forcing the linear lower-bound sieve function $f(s) = 0$ for $0 < s < 2$, and $f(2) = 0$ by continuity; Friedlander–Iwaniec, Section 16.1), so congruence information up to level $D \le x^{1 - \varepsilon}$ alone cannot yield a main-term lower bound of order $x/\log x$ for primes without supplementary bilinear or parity-breaking input.

## Depends on

- [Prime number theorem](../../prime-number-theorem/prime-number-theorem/prime-number-theorem.md)

## Proof depends on

- [Prime number theorem](../../prime-number-theorem/prime-number-theorem/prime-number-theorem.md)
- [Brun's combinatorial sieve and fundamental lemma](brun-combinatorial-sieve-fundamental-lemma.md)

## Expansion

Break the proof into: (1) verifying by complete multiplicativity of $\lambda(n) = (-1)^{\Omega(n)}$ that $\sum_{n \le x,\, d \mid n} \lambda(n) = \lambda(d) \sum_{m \le x/d} \lambda(m)$ for every $d \ge 1$; (2) deducing from the Prime Number Theorem with de la Vallée Poussin error term (applied to $\zeta(2s)/\zeta(s) = \sum_{n=1}^{\infty} \lambda(n) n^{-s}$) that $\bigl|\sum_{m \le y} \lambda(m)\bigr| \ll_A y (\log y)^{-A}$ for every $A > 0$ and $y \ge 2$; (3) combining (1) and (2) for $y = x/d \ge x^\varepsilon$ to show $\sum_{n \le x,\, d \mid n} a_n^\pm = \frac{x}{d} + O_{\varepsilon, A}\bigl(\frac{x}{d(\log x)^A}\bigr)$ uniformly for $1 \le d \le x^{1 - \varepsilon}$; and (4) evaluating $S(\mathcal{A}^+, z)$ and $S(\mathcal{A}^-, z)$ for $z = x^{1/2 - \delta}$ to show that any linear lower-bound sieve function $f(s)$ must vanish for $s \le 2$ (and $F(s) \ge 2e^\gamma / s$ for $s \le 2$).

## Sources

- A. Selberg, *Lectures on Sieves*, in *Collected Papers*, Vol. II, Springer (1991), pp. 65–247, Section 20.
- E. Bombieri, *The asymptotic sieve*, Mem. Accad. Naz. dei XL (5) 1/2 (1975/76), 243–269.
- J. Friedlander and H. Iwaniec, [*Opera de Cribro*](https://doi.org/10.1090/coll/057), AMS Colloquium Publications 57 (2010), Chapter 16, Section 16.1, pp. 311–314.
