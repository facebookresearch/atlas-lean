# Regular points of a disintegration

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$ and a disintegration $(\pi_x)_{x \in \mathbb R}$. There is a set $S \subseteq \mathbb R$ with $\mu(S) = 1$ such that for every $x \in S$, every rational semiopen interval $B$ and every sequence $N_n = [x - \varepsilon_n, x + \varepsilon_n]$ with $\varepsilon_n \downarrow 0$,

$$\lim_{n \to \infty} \frac{1}{\mu(N_n)} \int_{N_n} |\pi_t(B) - \pi_x(B)|\,d\mu(t) = 0 .$$

## Depends on

- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Proof depends on

- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Expansion

The proof represents $\mu$ as the image of Lebesgue measure under its quantile function $G_\mu$, lifts $\pi$ to a measure $\tilde\pi$ with first marginal $\lambda|_{[0, 1]}$, chooses the disintegration $\pi_x = \tilde\pi_{F_\mu(x)}$ at non-atoms and the average of $\tilde\pi_s$ over $G_\mu^{-1}(\{x\})$ at atoms, and transfers the regular points of the lemma on the unit interval through $G_\mu$. A proof must also establish: that the conclusion for this particular disintegration carries over to every disintegration (they agree only almost everywhere, and the limit involves the value at the point $x$); and the identification $F_\mu(t) = s$ almost surely used in the change of variables (40). Until these are in place, this page is not ready.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the construction before Lemma B.2, Lemma B.2 and its proof.
