# Velocity averaging for renormalized approximations

Fix $\theta>0$ and write $T=\partial_t+v\cdot\nabla_x$. Let $(f_n)$ be relatively weakly compact in

$$
L^1\big((0,\theta)\times\mathbb{R}^d_x\times\mathbb{R}^d_v\big).
$$

Suppose there are uniformly Lipschitz functions $\beta^\nu:\mathbb{R}\to\mathbb{R}$, all vanishing at $0$, such that $\beta^\nu(s)\to s$ locally uniformly as $\nu\to\infty$, and such that for every $\nu$ the sequence

$$
\big(T(\beta^\nu(f_n))\big)_n
$$

is relatively weakly compact in local $L^1$. If $f_n\rightharpoonup f$ weakly in $L^1$ and $(\psi_n)$ is bounded in $L^\infty$ with $\psi_n\to\psi$ almost everywhere, then

$$
\left\|
\int f_n\psi_n\,dv - \int f\psi\,dv
\right\|_{L^1((0,\theta)\times\mathbb{R}^d_x)}
\longrightarrow 0.
$$

Thus velocity averages of $f_n$ converge strongly even though the transport equation is available only for the renormalizations $\beta^\nu(f_n)$.

## Depends on

None; the statement uses only the transport operator $T$, defined above.

## Proof depends on

- [Golse–Lions–Perthame–Sentis velocity-averaging compactness](golse-lions-perthame-sentis-velocity-averaging.md): compactness for each fixed renormalization

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §6.4, Proposition 7, p. 273, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
