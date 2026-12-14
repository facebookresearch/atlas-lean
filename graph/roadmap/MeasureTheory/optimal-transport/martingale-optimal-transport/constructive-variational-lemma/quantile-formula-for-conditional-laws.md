# Quantile formula for conditional laws

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$, let $F_\mu$ be the cumulative distribution function of $\mu$, and let $G_\mu$ be its quantile function. Fix a quantile lift $\tilde\pi$ and a disintegration $(\tilde\pi_s)_{s\in[0,1]}$. Write $\lambda$ for Lebesgue measure on $[0,1]$.

Define the kernel $(\pi_x)_{x\in\mathbb R}$ by equation (B.4):

$$
\pi_x=
\begin{cases}
\tilde\pi_{F_\mu(x)},&\mu(\{x\})=0,\\[2mm]
\displaystyle\frac{1}{\mu(\{x\})}
\int_{G_\mu^{-1}(\{x\})}\tilde\pi_s\,d\lambda(s),
&\mu(\{x\})>0.
\end{cases}
$$

The measure-valued integral in the atomic case is evaluated on a Borel set $B\subseteq\mathbb R$ as $\int_{G_\mu^{-1}(\{x\})}\tilde\pi_s(B)\,d\lambda(s)$.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Proof depends on

None; this is a definition.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, proof of Lemma B.2, equation (B.4).
