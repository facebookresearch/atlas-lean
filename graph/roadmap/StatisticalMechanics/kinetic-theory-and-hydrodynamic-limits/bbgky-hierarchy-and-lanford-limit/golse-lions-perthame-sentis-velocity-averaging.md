# Golse–Lions–Perthame–Sentis velocity-averaging compactness

Fix $\theta>0$ and write $T=\partial_t+v\cdot\nabla_x$. Let $(g_n)$ be relatively weakly compact in

$$
L^1\big((0,\theta)\times\mathbb{R}^d_x\times\mathbb{R}^d_v\big),
$$

and suppose that $(Tg_n)$ is relatively weakly compact in the corresponding local $L^1$ space. If $(\psi_n)$ is bounded in

$$
L^\infty\big((0,\theta)\times\mathbb{R}^d_x\times\mathbb{R}^d_v\big)
$$

and converges almost everywhere to $\psi$, then the velocity averages

$$
\left(\int_{\mathbb{R}^d} g_n(t,x,v)\psi_n(t,x,v)\,dv\right)_n
$$

are relatively compact in $L^1((0,\theta)\times\mathbb{R}^d_x)$ for the norm topology.

In particular, if $g_n\rightharpoonup g$ weakly in $L^1$, then

$$
\left\|
\int g_n\psi_n\,dv - \int g\psi\,dv
\right\|_{L^1((0,\theta)\times\mathbb{R}^d_x)}
\longrightarrow 0.
$$

## Depends on

None.

## Proof depends on

- [Dunford–Pettis weak compactness criterion](../../../Analysis/banach-spaces/duality-and-weak-topologies/dunford-pettis-compactness.md): localization and uniform integrability of the weakly compact sequences
- [Egorov's theorem on a finite-measure set](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/egorov-s-theorem/tendsto-uniformly-on-of-ae-tendsto.md): replacement of almost-everywhere convergence by uniform convergence off a set of arbitrarily small measure

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §§6.1–6.2, Proposition 5 and Corollary 2, pp. 270–272, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
