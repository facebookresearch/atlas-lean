# Itô formula for the empirical measure of Dyson Brownian motion

Let $N\ge2$, $\beta\ge1$, and let $\lambda(t)$ be the strong solution of the [Dyson Brownian motion](dyson-brownian-motion-sde.md) equation started at $\lambda(0)\in\overline{\Delta_N}$, with empirical measure $L_N(t)=N^{-1}\sum_i\delta_{\lambda_i(t)}$.

1. For every twice continuously differentiable $f:\mathbb R\to\mathbb C$ with $f'$ and $f''$ bounded, and every $t\ge0$,

$$
\langle L_N(t),f\rangle=\langle L_N(0),f\rangle+\int_0^t\frac{1}{2N^2}\sum_{i\ne j}\frac{f'(\lambda_i(s))-f'(\lambda_j(s))}{\lambda_i(s)-\lambda_j(s)}\,ds+\int_0^t\frac{1}{\beta N^2}\sum_i f''(\lambda_i(s))\,ds+M^f_N(t),
$$

where $M^f_N(t)=\frac1N\sqrt{\frac{2}{\beta N}}\sum_i\int_0^t f'(\lambda_i(s))\,dB^i_s$ is a martingale. The first integrand is bounded by $\|f''\|_\infty/2$, the second by $\|f''\|_\infty/(\beta N)$, and $\mathbb E\sup_{t\le T}|M^f_N(t)|^2\le 8T\|f'\|_\infty^2/(\beta N^2)$.

2. For $z\in\mathbb C\setminus\mathbb R$, the empirical Cauchy transform $G_N(t,z)=N^{-1}\sum_i(z-\lambda_i(t))^{-1}$ satisfies

$$
G_N(t,z)=G_N(0,z)-\int_0^t G_N(s,z)\,\partial_zG_N(s,z)\,ds+\Bigl(\frac2\beta-1\Bigr)\frac{1}{2N}\int_0^t\partial_z^2G_N(s,z)\,ds+M_N(t,z),
$$

with $|\partial_z^2G_N|\le2/|\operatorname{Im}z|^3$ and $\mathbb E\sup_{t\le T}|M_N(t,z)|^2\le 8T/(\beta N^2|\operatorname{Im}z|^4)$.

## Depends on

- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](dyson-non-collision-and-matrix-brownian-motion.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Itô isometry for progressive integrands](../../../../stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Doob's $L^2$ maximal inequality in continuous time](../../../../martingales/doob-s-maximal-inequalities/lintegral-i-sup-sq-le-of-continuous.md)

## Proof sketch

**Item 1.** Apply Itô's formula to each $f(\lambda_i)$ and average, for the real and the imaginary part of $f$. Pairing $(i,j)$ with $(j,i)$ in the repulsion terms gives the divided differences of $f'$. They are bounded by $\|f''\|_\infty$, so one may integrate from positive times and pass to time zero, even when coordinates coincide at the start. As the coordinate Brownian motions are independent, the Itô isometry bounds the second moment of $M^f_N(T)$ by $\frac{2}{\beta N^3}\cdot N\,T\|f'\|_\infty^2$, and Doob's inequality gives the bound for the supremum.

**Item 2.** Take $f_z(x)=(z-x)^{-1}$. With $a=(z-x)^{-1}$ and $b=(z-y)^{-1}$ the divided difference of $f_z'$ is $ab(a+b)$, and its continuous value at $x=y$ is $f_z''(x)$. Adding the diagonal terms to the pair sum makes it the full double sum, which is $G_N\cdot\frac1N\sum_i f_z'(\lambda_i)=-G_N\,\partial_zG_N$, and leaves the coefficient $\frac{1}{\beta N^2}-\frac{1}{2N^2}$ in front of $\sum_i f_z''(\lambda_i)$. Here $f_z''=\partial_z^2f_z$ and $|f_z'|\le|\operatorname{Im}z|^{-2}$.

## Expansion

A good expansion first compares item 1 with the Itô formula for real test functions in the book cited below. It then states on separate pages: the integrability of the repulsion terms $(\lambda_i-\lambda_j)^{-1}$ on $[0,t]$ for a start in $\overline{\Delta_N}$; item 1 with its bounds; and item 2, as the case $f(x)=(z-x)^{-1}$ of item 1.

## Sources

- The main result is derived here, with its constants.
- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 4, Section 4.3, Lemma 4.3.12 and (4.3.26), for the Itô formula with real test functions, with the bracket of the martingale and the origin of the diagonal term after it, and (4.3.37), for the choice $f(x)=(z-x)^{-1}$ in the limit equation; read in the [authors' draft](http://cims.nyu.edu/~zeitouni/cupbook.pdf).
- S. Li, X.-D. Li, and Y.-X. Xie, [*Generalized Dyson Brownian motion, McKean–Vlasov equation and eigenvalues of random matrices*](https://arxiv.org/abs/1303.1240v1), Section 3.1.1, (27), for the same identity with an external drift, and Remark 3.1, for the test function $(z-x)^{-1}$.
