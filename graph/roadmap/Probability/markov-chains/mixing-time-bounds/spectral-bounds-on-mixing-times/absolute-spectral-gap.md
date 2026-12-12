# Absolute spectral gap and l2 contraction factor of a reversible chain

Let $S$ be a finite set with decidable equality and at least two states. Let $P$ be a row-stochastic matrix on $S$, and let $\pi:S\to\mathbb R$ satisfy $\pi(x)>0$ for every $x$, $\sum_x\pi(x)=1$, and detailed balance $\pi(x)P(x,y)=\pi(y)P(y,x)$.

For functions $f,g:S\to\mathbb R$, write

$$
\langle f,g\rangle_\pi=\sum_x\pi(x)f(x)g(x),
\qquad (Pf)(x)=\sum_yP(x,y)f(y),
$$

and let $M_0$ be the nonzero functions with $\sum_x\pi(x)f(x)=0$. Define the absolute Rayleigh contraction factor and the weighted $L^2$ contraction factor by

$$
\lambda_\ast=\sup_{f\in M_0}\frac{|\langle f,Pf\rangle_\pi|}{\langle f,f\rangle_\pi},
\qquad
\kappa_2=\sup_{f\in M_0}\sqrt{\frac{\langle Pf,Pf\rangle_\pi}{\langle f,f\rangle_\pi}}.
$$

Then $\lambda_\ast=\kappa_2$. Moreover, $\lambda_\ast$ is the greatest element of

$$
\left\{|r|:\exists f\in M_0,\ Pf=rf\right\},
$$

and the absolute spectral gap $\gamma_\ast=1-\lambda_\ast$ lies in $[0,1]$.

## Remarks

- [Mean-zero eigenvalues of an irreducible reversible chain](../mean-zero-eigenvalues-iff-of-irreducible.md)
- [Relaxation time](../relaxation-time.md)
- [Relaxation time as the reciprocal of the absolute gap](../relaxation-time-eq-inv.md)
- [Infinite relaxation time at zero absolute gap](../relaxation-time-eq-top-of-gap-eq-zero.md)
- [Spectral gap of a finite Markov kernel](../../dirichlet-forms/spectral-gap.md)
- [Ordinary and absolute gaps of a lazy reversible chain](../spectral-gap-eq-and-lazy.md)

## Sources

- David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017, Chapter 12.
