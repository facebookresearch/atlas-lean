# Quantile lift of a transport plan

Let $\pi$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R^2$ with first marginal $\mu$, and let $G_\mu$ be the [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of $\mu$. Write $\lambda_{[0,1]}$ for Lebesgue measure restricted to $[0,1]$.

Let $(U,Y)$ be random variables such that $U$ has law $\lambda_{[0,1]}$ and $(G_\mu(U),Y)$ has law $\pi$. Define the lifted measure $\tilde\pi$ to be the law of $(U,Y)$.

Fix a disintegration $(\tilde\pi_s)_{s\in[0,1]}$ of this lifted measure with respect to $\lambda_{[0,1]}$: probability measures $\tilde\pi_s$ on $\mathbb R$ such that $s\mapsto\tilde\pi_s(B)$ is Borel and $\tilde\pi(A\times B)=\int_A\tilde\pi_s(B)\,ds$ for all Borel sets $A\subseteq[0,1]$ and $B\subseteq\mathbb R$.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Expansion

- Prove that there exist random variables $U$ and $Y$ such that $U$ has law $\lambda_{[0,1]}$ and $(G_\mu(U),Y)$ has law $\pi$ (Beiglböck and Juillet, 2016, Appendix B.1, construction before Lemma B.2).

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.2 (disintegrations); Appendix B.1, the construction before Lemma B.2.
