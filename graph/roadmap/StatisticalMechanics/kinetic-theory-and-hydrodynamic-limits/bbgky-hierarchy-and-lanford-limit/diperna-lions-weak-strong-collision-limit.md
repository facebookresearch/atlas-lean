# Weak–strong convergence of the Boltzmann collision averages

Let $(f_n)$ be the DiPerna–Lions approximations and let $f$ be a weak $L^1$ limit. Write

$$
A_n(V)=\int_{\mathbb{S}^{d-1}}q_n(V,\omega)\,d\omega,
\qquad
A(V)=\int_{\mathbb{S}^{d-1}}q(V,\omega)\,d\omega.
$$

After passing to a subsequence, for every $\theta>0$ one has

$$
\int f_n\,dv \longrightarrow \int f\,dv
$$

strongly in $L^1((0,\theta)\times\mathbb{R}^d_x)$ and almost everywhere. For every $R>0$,

$$
A_n*f_n \longrightarrow A*f
$$

strongly in $L^1((0,\theta)\times\mathbb{R}^d_x\times B_R(0)_v)$ and almost everywhere.

Moreover, for either sign and every bounded $\varphi(t,x,v)$ with compact support in $v$,

$$
\frac{\int Q_n^\pm(f_n,f_n)\varphi\,dv}
     {1+\int f_n\,dv}
\longrightarrow
\frac{\int Q^\pm(f,f)\varphi\,dv}
     {1+\int f\,dv}
$$

strongly in $L^1((0,\theta)\times\mathbb{R}^d_x)$.

## Depends on

- [Truncated Boltzmann approximations with uniform entropy bounds](diperna-lions-truncated-boltzmann-approximations.md): the kernels $q_n$, collision frequencies $A_n$, and normalized gain and loss terms $Q_n^\pm$
- [Gérard's Boltzmann collision operator and entropy production](gerard-boltzmann-collision-operator-and-entropy-production.md): the collision frequency $A$ and gain and loss terms $Q^\pm$
- [Weak $L^1$ compactness of the DiPerna–Lions approximations](diperna-lions-weak-l1-compactness.md): the weakly convergent subsequence

## Proof depends on

- [Weak compactness of normalized Boltzmann gain and loss terms](diperna-lions-collision-terms-weak-compactness.md): local weak compactness of the collision terms used in Proposition 8
- [Velocity averaging for renormalized approximations](diperna-lions-renormalized-velocity-averaging.md): strong convergence of the velocity averages and collision-frequency convolutions

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §7.1, Proposition 8, pp. 273–274, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
