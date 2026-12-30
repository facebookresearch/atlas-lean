# Laplace–Stieltjes transform of the equilibrium residual time

Let $B$ be a nonnegative random variable with $0<b=E[B]<\infty$. Let $R$ have the equilibrium residual law, with density $\Pr(B>t)/b$ for $t\ge 0$ and zero for $t<0$. For $X=B,R$ put $\widetilde X(s)=E[e^{-sX}]$ for real $s\ge 0$. Then

$$
\widetilde R(s)=\frac{1-\widetilde B(s)}{sb}\quad(s>0),\qquad \widetilde R(0)=1.
$$

The density is required of $R$, not of $B$.

## Expansion

Separate the formula for $E[1-e^{-sB}]$ as an integral of the tail $\Pr(B>t)$, which needs an exchange of expectation and integral for a nonnegative $B$ with an arbitrary law, from the passage to the law of $R$ through its density.

## Depends on

- [Equilibrium residual service time](residual-service-time-seen-by-a-random-arrival.md)

## Proof depends on

- [Tonelli’s theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

The source assumes that $B$ has a density. The general case is derived here. The proof is in the commit message.

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.7 (the residual density) and §7.8, the display before equation (7.17) (the transform).
