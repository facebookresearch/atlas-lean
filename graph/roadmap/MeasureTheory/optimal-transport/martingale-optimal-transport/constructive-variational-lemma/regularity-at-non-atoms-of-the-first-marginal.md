# Regularity at non-atoms of the first marginal

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$, let $F_\mu$ be its cumulative distribution function, and let $G_\mu$ be its quantile function. Fix a quantile lift $\tilde\pi$ and its disintegration $(\tilde\pi_s)_{s\in[0,1]}$. Fix a full-Lebesgue-measure set $R\subseteq(0,1)$ given by Lemma B.1, let $D$ be the exceptional set of quantile parameters, and put $S=G_\mu(R\setminus D)$. Let $(\pi_t)_{t\in\mathbb R}$ be the family of probability measures given by equation (B.4).

Let $x\in S$ satisfy $\mu(\{x\})=0$. Then for every rational semiopen interval $B$ and every sequence $N_n=[x-\varepsilon_n,x+\varepsilon_n]$ with $\varepsilon_n>0$ and $\varepsilon_n\downarrow0$,

$$
\lim_{n\to\infty}\frac{1}{\mu(N_n)}\int_{N_n}|\pi_t(B)-\pi_x(B)|\,d\mu(t)=0.
$$

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [Exceptional parameters of the quantile function](exceptional-parameters-of-the-quantile-function.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)
- [Quantile formula for conditional laws](quantile-formula-for-conditional-laws.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Proof depends on

- [Quantile representation and exceptional parameters](quantile-representation-and-exceptional-parameters.md)
- [Monotonicity of the quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-mono-on.md)
- [Jensen's inequality for integrals](../../../integration/jensen-s-inequality-for-integrals/README.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)
- The non-atomic case of the proof of Lemma B.2: for $s_0\in R\setminus D$ with $G_\mu(s_0)=x$, the sets $M_n=G_\mu^{-1}(N_n)$ are intervals containing $s_0$ in their interior with $0<\lambda(M_n)=\mu(N_n)\to0$; equation (B.5) bounds the average over $N_n$ by the average of $|\tilde\pi_s(B)-\tilde\pi_{s_0}(B)|$ over $M_n$, to which Lemma B.1 applies.
- Property (ii) in that proof: on non-atomic fibers, $G_\mu(s)=t$ implies $F_\mu(t)=s$ or $s$ is a discontinuity point of $G_\mu$, and hence $F_\mu(t)=s$ almost surely. This source claim requires a proof.

## Expansion

A proof of property (ii) is required: the non-atomic-fiber identification $F_\mu(t)=s$ almost surely when $G_\mu(s)=t$, including its use at the chosen regular parameter $s_0$. The source uses this identification together with Jensen's inequality on atomic fibers in equation (B.5), then applies Lemma B.1 to $M_n$. The proof chain remains unresolved until the identification has a proof.

## Remarks

The source's claims beyond the statement above.

> We can separate the push-forward measure $\mu=(G_\mu)_\#\lambda$ into its atomic and its continuous part and integrate accordingly, and thus obtain
>
> $$
> \begin{aligned}
> &\frac{1}{\mu(N_n)}\int_{N_n}|\pi_t(B)-\pi_x(B)|\,d\mu(t)\\
> &\qquad=\frac{1}{\lambda(M_n)}\int_{M_n}|\pi_{G_\mu(s)}(B)-\pi_x(B)|\,d\lambda(s)\\
> &\qquad\leq\frac{1}{\lambda(M_n)}\int_{M_n}|\tilde\pi_s(B)-\tilde\pi_{s_0}(B)|\,d\lambda(s).
> \end{aligned}
> $$

— Beiglböck and Juillet, Appendix B.1, proof of Lemma B.2, non-atomic case, equation (B.5).

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, proof of Lemma B.2, non-atomic case, equation (B.5) and properties (i)–(ii).
