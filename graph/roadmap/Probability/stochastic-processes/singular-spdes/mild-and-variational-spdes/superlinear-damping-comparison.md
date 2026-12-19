# Comparison for superlinear damping with bounded forcing

Let $T>0$, $\lambda>1$, $c_1>0$, $c_2\ge0$, and $f:[0,T]\to[0,\infty)$ be differentiable. Here $f'(s)$ is the limit of $(f(s+h)-f(s))/h$ as $h\to0$ within the interval, one-sided at $0$ and $T$. Powers of nonnegative bases are real powers. If $f'(s)+c_1 f(s)^\lambda\le c_2$ for every $s\in[0,T]$, then for $0<t\le T$,

$$
\begin{aligned}
f(t)&\le \max\left\{\frac{f(0)}{(1+t(\lambda-1)c_1 f(0)^{\lambda-1}/2)^{1/(\lambda-1)}},
\left(\frac{2c_2}{c_1}\right)^{1/\lambda}\right\}\\
&\le\max\left\{\left(t(\lambda-1)c_1/2\right)^{-1/(\lambda-1)},\left(\frac{2c_2}{c_1}\right)^{1/\lambda}\right\}.
\end{aligned}
$$

The second bound is independent of $f(0)$; the first expression also applies when $f(0)=0$.

## Depends on

- [Real powers](../../../../Analysis/special-functions/elementary-transcendental-functions/real-powers/rpow.md)

## Proof depends on

- [Derivative of a power law on positive inputs](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md)
- [Mean-value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Expansion

Record the threshold-crossing argument and separation of variables above the threshold $(2c_2/c_1)^{1/\lambda}$. For application to a singular parabolic equation, the comparison is on an interval with a strictly positive left endpoint, where its forcing bound is finite.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), Lemma 3.8 and its proof, pp. 1218–1219.
