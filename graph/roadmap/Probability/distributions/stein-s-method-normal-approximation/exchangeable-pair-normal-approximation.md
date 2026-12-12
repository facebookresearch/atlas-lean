# Stein's exchangeable-pair normal approximation theorem

If an exchangeable pair satisfies the linear regression condition E[W'-W|W] = -lambda W, the Wasserstein distance from W to the standard normal is controlled by the fluctuation of the conditional variance and the third moment of the increment.

**Theorem (Stein's exchangeable-pair bound).** Let $(W,W')$ be an exchangeable pair of real random variables with $EW=0$, $EW^2=1$ and $E|W'-W|^3<\infty$, and suppose there is $\lambda\in(0,1)$ with

$$
E[W'-W\mid W]=-\lambda W\quad\text{almost surely}.
$$

Then, with $Z\sim N(0,1)$,

$$
d_W\big(\mathcal L(W),N(0,1)\big)\le\sqrt{\frac{2}{\pi}}\,E\Big|1-\frac{1}{2\lambda}E\big[(W'-W)^2\mid W\big]\Big|+\frac{1}{3\lambda}E|W'-W|^3 .
$$

If moreover $|W'-W|\le\delta$ almost surely, the Kolmogorov distance satisfies an analogous bound of order $\delta+\delta^3/\lambda+\lambda^{-1}(\operatorname{Var}E[(W'-W)^2\mid W])^{1/2}$.

## Expansion

For a Stein solution $f$, exchangeability gives $E[(W'-W)(f(W')+f(W))]=0$, so $E[Wf(W)]=(2\lambda)^{-1}E[(W'-W)(f(W')-f(W))]$; a Taylor expansion of $f(W')-f(W)$ produces $E[f'(W)(2\lambda)^{-1}(W'-W)^2]$ plus a remainder bounded by $\|f''\|_\infty E|W'-W|^3/(4\lambda)$. Comparing with $Ef'(W)$ and using the derivative bounds of the Stein solution gives the result. The Kolmogorov version needs the smoothing argument for indicator test functions.

## Depends on

- [Stein's method Wasserstein bound for sums of independent variables](stein-wasserstein-bound-for-independent-sums.md)

## Proof depends on

- [Stein's method Wasserstein bound for sums of independent variables](stein-wasserstein-bound-for-independent-sums.md)

## Sources

- Y. Rinott and V. Rotar, On coupling constructions and rates in the CLT for dependent summands with applications to the antivoter model and weighted U-statistics, Annals of Applied Probability 7(4) (1997), 1080-1105, exchangeable-pair theorem, <https://doi.org/10.1214/aoap/1043862425>
- L. H. Y. Chen, L. Goldstein and Q.-M. Shao, Normal Approximation by Stein's Method, Probability and Its Applications, Springer (2011), Chapter 4 (L1 Bounds) and Chapter 5 (L-infinity by Bounded Couplings), <https://doi.org/10.1007/978-3-642-15007-4>
