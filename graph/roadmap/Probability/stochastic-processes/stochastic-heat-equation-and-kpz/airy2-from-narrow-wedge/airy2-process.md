# The Airy$_2$ process

Let $\operatorname{Ai}$ be the Airy function of the page [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md). The **extended Airy kernel** is the function of $(\tau,\xi;\tau',\xi')\in(\mathbb R\times\mathbb R)^2$ given by

$$
K(\tau,\xi;\tau',\xi')=\begin{cases}\displaystyle\int_0^\infty e^{-\lambda(\tau-\tau')}\operatorname{Ai}(\xi+\lambda)\operatorname{Ai}(\xi'+\lambda)\,d\lambda, & \tau\ge\tau',\\[6pt] \displaystyle-\int_{-\infty}^0 e^{-\lambda(\tau-\tau')}\operatorname{Ai}(\xi+\lambda)\operatorname{Ai}(\xi'+\lambda)\,d\lambda, & \tau<\tau'.\end{cases}
$$

The **Airy$_2$ process** is the real-valued stochastic process $(\mathcal A_2(\tau))_{\tau\in\mathbb R}$ with the following finite-dimensional distributions. For $m\ge1$, $\tau_1<\dots<\tau_m$ and $\xi_1,\dots,\xi_m\in\mathbb R$, let $\chi$ be the function on $\{\tau_1,\dots,\tau_m\}\times\mathbb R$ with $\chi(\tau_j,x)=1$ if $x>\xi_j$ and $\chi(\tau_j,x)=0$ otherwise. Then

$$
\mathbb P\bigl(\mathcal A_2(\tau_1)\le\xi_1,\dots,\mathcal A_2(\tau_m)\le\xi_m\bigr)=\det(I-\chi K\chi)_{L^2(\{\tau_1,\dots,\tau_m\}\times\mathbb R)},
$$

the Fredholm determinant on $L^2(\{\tau_1,\dots,\tau_m\}\times\mathbb R)$, with counting measure on $\{\tau_1,\dots,\tau_m\}$ and Lebesgue measure on $\mathbb R$, given by its Fredholm expansion

$$
\det(I-\chi K\chi)=1+\sum_{n=1}^\infty\frac{(-1)^n}{n!}\sum_{j_1,\dots,j_n=1}^m\int_{\xi_{j_1}}^\infty\!\!\cdots\int_{\xi_{j_n}}^\infty\det\bigl[K(\tau_{j_k},x_k;\tau_{j_l},x_l)\bigr]_{k,l=1}^n\,dx_1\cdots dx_n .
$$

These distributions determine the law of $\mathcal A_2$ on $\mathbb R^{\mathbb R}$ with its product $\sigma$-algebra.

**Conventions.** Johansson writes the determinant as $\det(I+f^{1/2}Kf^{1/2})$ with $f=-\chi$. Prähofer and Spohn introduced the process as the top line of their Airy field, whose space-time correlations are given by the same kernel, and call it the Airy process.

## Depends on

- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)

## Sources

- K. Johansson, *Discrete polynuclear growth and determinantal processes*, Comm. Math. Phys. 242 (2003), 277–329, <https://doi.org/10.1007/s00220-003-0945-y>; read in the arXiv version math/0206208v2 (November 2002), §1.1, (1.9)–(1.10), p. 3, where the Airy process of Prähofer and Spohn is defined by these finite-dimensional distributions.
- M. Prähofer and H. Spohn, *Scale invariance of the PNG droplet and the Airy process*, J. Stat. Phys. 108 (2002), 1071–1106, <https://doi.org/10.1023/A:1019791415147>; read in the arXiv version math/0105240v3 (April 2002), §4: the extended kernel (4.8)–(4.9), p. 20, the Airy field (4.10), p. 20, and Definition 4.2, p. 23.
