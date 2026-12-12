# Transform of the equilibrium residual service time

Let $B$ be a nonnegative random variable with $0<\mathbb E B<\infty$ and Laplace–Stieltjes transform $\widetilde B(s)=\mathbb E[e^{-sB}]$. Let $R$ have the equilibrium residual density $\mathbb P(B>t)/\mathbb E B$ on $t\ge0$. Then for every $s>0$,

$$
\widetilde R(s)=\mathbb E[e^{-sR}]=\frac{1-\widetilde B(s)}{s\mathbb E B}.
$$

The formula is for the equilibrium residual law and does not require $B$ itself to have a density.

## Depends on

- [Residual service time seen by a random arrival](residual-service-time-seen-by-a-random-arrival.md): the equilibrium residual density.

## Proof

Use the residual density and interchange the nonnegative integrals. The strict inequality $t<B$ gives the same integral as including its upper endpoint:

$$
\begin{aligned}
\mathbb E[e^{-sR}]
&=\frac{1}{\mathbb E B}\int_0^\infty e^{-st}\mathbb P(B>t)\,dt\\
&=\frac{1}{\mathbb E B}\mathbb E\left[\int_0^B e^{-st}\,dt\right]\\
&=\frac{1-\mathbb E[e^{-sB}]}{s\mathbb E B}.
\end{aligned}
$$

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §§7.7–7.8, pp. 71–72. The calculation before (7.17) gives the transform; integrating the nonnegative tail expression directly gives the same identity for service laws with atoms.
