# Kallianpur–Robbins and Darling–Kac limit theorem for Brownian additive functionals

For any integrable nonnegative potential $V \in L^1(\mathbb{R})$ with positive total mass, the additive functional $\int_0^t V(B_s)\,ds$ normalized by $\sqrt{t}$ converges in distribution to the half-normal (Mittag-Leffler of index $1/2$) multiple of $\int_{\mathbb{R}} V(x)\,dx$.

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion started at $x_0 \in \mathbb{R}$, and let $V : \mathbb{R} \to [0, \infty)$ be a measurable function such that

$$
c = \int_{\mathbb{R}} V(x)\,dx \in (0, \infty).
$$

Then as $t \to \infty$, the rescaled additive functional $t^{-1/2} \int_0^t V(B_s)\,ds$ converges in distribution to $c\,|Z|$, where $Z \sim \mathcal{N}(0, 1)$ (equivalently, to $c\,L_1^0$, where $L_t^0$ is the Brownian local time at the origin under the occupation-times normalization $\int_0^t g(B_s)\,ds = \int_{\mathbb{R}} g(a) L_t^a\,da$). In particular, for every integer $k \ge 0$, the limiting Mittag-Leffler-$1/2$ moments are

$$
\mathbb{E}\bigl[(c\,|Z|)^k\bigr] = c^k \frac{2^{k/2} \Gamma\bigl((k + 1)/2\bigr)}{\sqrt{\pi}} = c^k \frac{k!}{2^{k/2} \Gamma(k/2 + 1)}.
$$

## Depends on

- [Brownian additive functional](../../../markov-properties-and-paths-of-brownian-motion/brownian-exponential-resolvent/brownian-additive-functional.md)
- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Occupation-times density formula for Brownian motion](../../brownian-local-time-and-excursions/occupation-times-density-formula.md)

## Proof depends on

- [Occupation-times density formula for Brownian motion](../../brownian-local-time-and-excursions/occupation-times-density-formula.md)
- [Lévy's identity for reflected Brownian motion and local time](../../brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)
- [The running maximum has the law of $|B_t|$](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/map-i-sup-eq-map-abs.md)

## Sources

- G. Kallianpur and H. Robbins, *Ergodic property of the Brownian motion process*, Proc. Natl. Acad. Sci. USA 39(6) (1953), 525–533, [PNAS](https://doi.org/10.1073/pnas.39.6.525).
- D. A. Darling and M. Kac, *On occupation times for Markoff processes*, Trans. Amer. Math. Soc. 84(2) (1957), 444–458, Theorem 1, [AMS](https://doi.org/10.1090/S0002-9947-1957-0084222-7).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), Chapter XIII, [Springer](https://doi.org/10.1007/978-3-662-06400-9).
