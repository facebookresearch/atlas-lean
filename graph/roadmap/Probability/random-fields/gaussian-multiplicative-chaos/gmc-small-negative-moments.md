# Small negative moments of subcritical Gaussian multiplicative chaos

The mass that subcritical Gaussian multiplicative chaos gives a nonempty open set has finite moments of every order between $0$ and some $q_0 < 0$ that depends only on $\gamma$ and $d$.

Let $d \ge 1$, let $D \subset \mathbb{R}^d$ be a bounded domain, and let $h$ be a log-correlated Gaussian field on $D$ whose covariance kernel

$$
K(x, y) = \log\frac{1}{|x - y|} + g(x, y)
$$

has $g$ continuous on $\bar D \times \bar D$ and satisfies $\iint K(x, y) f(x) f(y)\, dx\, dy > 0$ for every nonzero smooth function $f$ with compact support in $D$. Let $0 \le \gamma < \sqrt{2d}$, and let $M_\gamma$ be the Gaussian multiplicative chaos of $h$ with respect to Lebesgue measure given by Kahane's theorem. Then there is $q_0 < 0$, depending only on $\gamma$ and $d$, such that

$$
\mathbb{E}\big[M_\gamma(U)^q\big] < \infty
$$

for every nonempty open set $U \subseteq D$ and every $q \in [q_0, 0]$. The case $\gamma = 0$ is included.

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md)

## Expansion

Link the results that the proof of Berestycki and Powell's Proposition 3.40 uses: the Girsanov lemma for Gaussian multiplicative chaos (Theorem 3.16 and Corollaries 3.17 and 3.18); the finiteness of the moments of order $q < 2 \wedge 2d/\gamma^2$ of the chaos with respect to a general reference measure (Proposition 3.37), through the energy bound of Lemma 3.38 and Corollary 3.39; and the FKG inequality for an almost surely continuous centred Gaussian field with nonnegative covariance (Theorem 3.41, for which the source refers to Pitt, 1982).

## Sources

- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering and pages as in arXiv:2404.16642v2: Chapter 3, Section 3.2 (the field and its regularization, pp. 77–80), Section 3.3, Theorem 3.2 (the chaos, p. 81), and Section 3.12, Proposition 3.40 (p. 115, proof pp. 115–116). The proof of Theorem 3.42 (p. 117) applies it to open sets $D_1, D_2$ of positive mass, for all $q \in [q_0, 0]$, noting that "$q_0$ depends only on $\mathbf{d}, \gamma$, as long as the base measure has strictly positive mass"; for Lebesgue measure the dimension $\mathbf{d}$ of the reference measure is $d$ (Section 3.2, p. 80), and "$\sigma$ also has dimension at least $\mathbf{d}$ when restricted to $D'$", a subset of positive mass (proof of Proposition 3.40, p. 115).
