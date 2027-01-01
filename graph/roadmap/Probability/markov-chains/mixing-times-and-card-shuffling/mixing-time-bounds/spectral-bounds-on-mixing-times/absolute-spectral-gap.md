# Absolute spectral gap and l2 contraction factor of a reversible chain

Let $S$ be a finite set with at least two states. Let $P$ be a row-stochastic matrix on $S$, and let $\pi:S\to\mathbb R$ satisfy $\pi(x)>0$ for every $x$, $\sum_x\pi(x)=1$, and detailed balance $\pi(x)P(x,y)=\pi(y)P(y,x)$.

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

The source's claims beyond the statement above. Other pages state them as follows.

- [For an irreducible reversible chain, the mean-zero eigenvalues are exactly the eigenvalues other than the simple eigenvalue one](../mean-zero-eigenvalues-iff-of-irreducible.md)
- [The relaxation time is the reciprocal of the absolute gap](../relaxation-time-eq-inv.md)
- [The relaxation time is infinite when the absolute gap is zero](../relaxation-time-eq-top-of-gap-eq-zero.md)
- [The ordinary spectral gap is the Dirichlet-form infimum](../../../dirichlet-forms/spectral-gap.md)
- [The lazy version of a reversible stochastic matrix is reversible and stochastic](../../mixing-times-of-markov-chains/lazy-mem-row-stochastic-and-detailed-bal.md)
- [For a lazy reversible chain, the ordinary and absolute gaps coincide and equal half the original ordinary gap](../spectral-gap-eq-and-lazy.md)

## Sources

- David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017, Chapter 12.
