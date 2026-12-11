# Finite Dyson evolution of the empirical Cauchy transform

For the drift-free $N$-particle Dyson motion with $\beta\ge1$, set $G_N(t,z)=N^{-1}\sum_i(z-\lambda_i(t))^{-1}$ for $z\in\mathbb C\setminus\mathbb R$. This uses the opposite sign to the convention $m(z)=\int (x-z)^{-1}\,dL_N(x)$. For each fixed nonreal $z$, almost surely for all $t\ge0$,

$$
G_N(t,z)=G_N(0,z)+M_N(t,z)+\int_0^t\left[-G_N(s,z)\partial_zG_N(s,z)+\frac{1/\beta-1/2}{N}\partial_z^2G_N(s,z)\right]ds.
$$

The complex martingale is $M_N(t,z)=N^{-1}\sqrt{2/(\beta N)}\sum_i\int_0^t(z-\lambda_i(s))^{-2}\,dB_i(s)$. For every finite $T>0$,

$$
\mathbb E\sup_{0\le t\le T}|M_N(t,z)|^2\le\frac{8T}{\beta N^2|\operatorname{Im}z|^4}.
$$

Both the finite-size correction and the typical martingale size tend to zero with $N$ at fixed nonreal $z$; the correction cancels at $\beta=2$.

## Depends on

- [Dyson Brownian motion stochastic differential equation](dyson-brownian-motion-sde.md)
- [Stieltjes transform of a probability measure](stieltjes-transform-and-inversion.md)

## Proof depends on

- [Test-function identity for the empirical Dyson measure](dyson-empirical-test-function-identity.md)
- [Doob's $L^2$ maximal inequality for right-continuous martingales](../../../martingales/stopping-times-and-martingale-problems/doob-l2-maximal-inequality-right-continuous.md)

## Proof sketch

Apply the test-function identity to the real and imaginary parts of $f_z(x)=(z-x)^{-1}$. If $a=(z-x)^{-1}$ and $b=(z-y)^{-1}$, then $K_{f_z}(x,y)=ab(a+b)$, including its continuous value when $x=y$. Thus half its double integral is $G_N\langle L_N,f_z'\rangle=-G_N\partial_zG_N$. Since $f_z''=\partial_z^2f_z$, the diagonal correction gives the displayed second derivative term. The real and imaginary stochastic integrals have terminal second moments whose sum is at most $2T/(\beta N^2|\operatorname{Im}z|^4)$ because $|f_z'(x)|\le|\operatorname{Im}z|^{-2}$. Apply the real maximal inequality to both components.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, [*An Introduction to Random Matrices*](https://doi.org/10.1017/CBO9780511801334), Cambridge University Press (2010), §4.3, Lemma 4.3.12 and equation (4.3.26) for the finite identity, with the resolvent substitution explained after equation (4.3.37) in the limit calculation ([authors' draft](http://cims.nyu.edu/~zeitouni/cupbook.pdf)). Here the substitution retains the finite diagonal correction and martingale.
- S. Li, X.-D. Li, and Y.-X. Xie, [*Generalized Dyson Brownian motion, McKean–Vlasov equation and eigenvalues of random matrices*](https://arxiv.org/abs/1303.1240v1), §3.1, equation (27) and the Cauchy-transform calculation in Remark 3.1. The identity above is the corresponding finite-particle calculation with zero external drift.
- S. Andraus and M. Katori, [*Characterizations of the hydrodynamic limit of the Dyson model*](https://arxiv.org/abs/1602.00449v1), RIMS Kôkyûroku Bessatsu B59 (2016), 157–173, equations (1.1), (1.5)–(1.6).
