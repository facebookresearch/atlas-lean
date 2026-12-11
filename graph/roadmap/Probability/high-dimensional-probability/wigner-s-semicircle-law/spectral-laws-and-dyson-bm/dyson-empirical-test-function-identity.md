# Test-function identity for the empirical Dyson measure

Fix $N\ge2$ and $\beta\ge1$. For the drift-free Dyson SDE, with diffusion coefficient $\sqrt{2/(\beta N)}$ and pair drift coefficient $1/N$, write $L_N(t)=N^{-1}\sum_i\delta_{\lambda_i(t)}$. For a real $C^2$ function $f$ with bounded first and second derivatives, define $K_f(x,y)=(f'(x)-f'(y))/(x-y)$ off the diagonal and $K_f(x,x)=f''(x)$. Then for all $t\ge0$, almost surely,

$$
\begin{aligned}
\langle L_N(t),f\rangle={}&\langle L_N(0),f\rangle+M_{N,f}(t)\\
 &+\frac12\int_0^t\iint K_f(x,y)\,L_N(s,dx)L_N(s,dy)\,ds
 +\frac{2/\beta-1}{2N}\int_0^t\langle L_N(s),f''\rangle\,ds,
\end{aligned}
$$

where $M_{N,f}=N^{-1}\sqrt{2/(\beta N)}\sum_i\int_0^{\cdot} f'(\lambda_i(s))\,dB_i(s)$. In particular for $T<\infty$,

$$
\mathbb E\sup_{0\le t\le T}|M_{N,f}(t)|^2\le\frac{8T\|f'\|_\infty^2}{\beta N^2}.
$$

## Depends on

- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)

## Proof depends on

- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)
- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Itô isometry for progressive integrands](../../../stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)

## Proof sketch

Apply Itô's formula to each $f(\lambda_i)$ and average. Pairing $(i,j)$ with $(j,i)$ gives the divided difference of $f'$. Completing the resulting pair sum by its continuous diagonal term subtracts $\langle L_N,f''\rangle/(2N)$ from the drift; the Brownian correction adds $\langle L_N,f''\rangle/(\beta N)$. The symmetrized kernel is bounded by $\|f''\|_\infty$, so one may integrate from positive times and pass continuously to time zero even for initially coincident coordinates. Independence of the coordinate Brownian motions gives the second moment of $M_{N,f}(T)$ by the Itô isometry. The sum contains $N$ terms, each at most $T\|f'\|_\infty^2$, with prefactor squared $2/(\beta N^3)$. Doob's inequality gives the asserted supremum estimate.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, [*An Introduction to Random Matrices*](https://doi.org/10.1017/CBO9780511801334), Cambridge University Press (2010), §4.3, Lemma 4.3.12, equation (4.3.26), and the martingale bracket and diagonal correction following it ([authors' draft](http://cims.nyu.edu/~zeitouni/cupbook.pdf)). Here the test function is time-independent.
- S. Li, X.-D. Li, and Y.-X. Xie, [*Generalized Dyson Brownian motion, McKean–Vlasov equation and eigenvalues of random matrices*](https://arxiv.org/abs/1303.1240v1), §3.1.1, equation (27) and the displayed martingale. The finite identity here keeps the same normalization and takes no external drift.
- S. Andraus and M. Katori, [*Characterizations of the hydrodynamic limit of the Dyson model*](https://arxiv.org/abs/1602.00449v1), RIMS Kôkyûroku Bessatsu B59 (2016), 157–173, equations (1.1)–(1.2) for the drift-free process.
