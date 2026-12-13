# Blyth's method for proving admissibility

Blyth's method proves admissibility of an estimator by exhibiting priors whose Bayes risks approach its Bayes risk faster than the prior mass of any open set shrinks, ruling out a strictly better competitor.

**Theorem (Blyth).** Let $\Theta \subseteq \mathbb{R}^k$ be open, let the risk function $\theta \mapsto R(\theta, \delta)$ be continuous for every decision rule $\delta$ with finite risk, and let $\delta_0$ have finite risk everywhere. Suppose there is a sequence of (possibly improper, $\sigma$-finite) priors $\pi_n$ on $\Theta$ with finite Bayes risks $r(\pi_n, \delta_0) = \int R(\theta, \delta_0)\, \pi_n(d\theta) < \infty$ and Bayes rules $\delta_n$, such that for every nonempty open set $U \subseteq \Theta$ there are $c > 0$ and $N$ with $\pi_n(U) \ge c$ for $n \ge N$, and

$$
r(\pi_n, \delta_0) - r(\pi_n, \delta_n) \to 0 \quad (n \to \infty).
$$

Then $\delta_0$ is admissible.

## Expansion

The proof is by contradiction: if $\delta'$ dominates $\delta_0$, continuity of risks gives $\varepsilon > 0$ and an open $U$ with $R(\theta, \delta') < R(\theta, \delta_0) - \varepsilon$ on $U$; then $r(\pi_n, \delta_0) - r(\pi_n, \delta_n) \ge r(\pi_n, \delta_0) - r(\pi_n, \delta') \ge \varepsilon \pi_n(U) \ge \varepsilon c$, contradicting the hypothesis. Formalization needs risk functions as measurable maps, Bayes rules with respect to $\sigma$-finite priors (generalized Bayes), and continuity of risks, which holds for exponential families with bounded-below losses.

## Depends on

- [Wald's complete class theorem](wald-complete-class-theorem.md)

## Proof depends on

- [Wald's complete class theorem](wald-complete-class-theorem.md)

## Sources

- C. R. Blyth, "On minimax statistical decision procedures and their admissibility", *The Annals of Mathematical Statistics*, 1951, Section 3, <https://doi.org/10.1214/aoms/1177729690>.
- E. L. Lehmann and G. Casella, "Theory of Point Estimation", *Springer*, 1998, Section 5.7, <https://doi.org/10.1007/b98854>.
