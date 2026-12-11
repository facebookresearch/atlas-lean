# Hairer’s KPZ enhanced data space

Use the tree names $b,V,U,P,Q$ and path spaces $\mathcal X_\tau$ of [the renormalized tree fields](kpz-renormalized-tree-convergence.md). Take the five representatives $\mathcal T_0=\{b,V,U,P,Q\}$, one for each displayed shape in Definition 2.1. Write $C_2^{3/4}$ for the two-point Hölder space of [the spatial rough components](kpz-spatial-rough-components.md). The ambient real Fréchet space is

$$
\mathcal W=\left(\bigoplus_{\tau\in\mathcal T_0}\mathcal X_\tau\right)
\oplus C(\mathbb R,C_2^{3/4})\oplus C(\mathbb R,C_2^{3/4}).
$$

A point is a tuple $\psi=((Y^\tau)_\tau,\mathbb Y,R)$, with the product topology and the compact-time topologies on the last two factors. For the base component $Y^b$, define $\Phi(t)=\int_{-\infty}^t P_{t-s}\partial_x^2Y^b(s)\,ds$ with $P$ the circle heat semigroup; the spatially constant mode does not enter. Write $\delta f(x,y)=f(y)-f(x)$. The subspace $\mathcal X\subset\mathcal W$ is given by the relations

$$
\begin{aligned}
\mathbb Y_t(x,z)-\mathbb Y_t(x,y)-\mathbb Y_t(y,z)&=\delta\Phi_t(x,y)\,\delta Y_t^b(y,z),\\
R_t(x,y)&=\delta(\partial_xY_t^Q)(x,y)-\partial_xY_t^U(x)\,\delta\Phi_t(x,y).
\end{aligned}
$$

Use the periodic arc convention of §3. With its topology induced by $\mathcal W$, this is the closed Polish space of enhanced data in the paper. Its random lift $\Psi:\Omega\to\mathcal X$ is the tuple of the limiting five tree fields and the two limiting rough components in (34). For every continuous linear functional $\ell$ on $\mathcal W$, $\ell(\Psi)$ belongs to the $L^2$-closed space of Gaussian polynomials of degree at most four in the noise, with the Wiener-chaos convention of Appendix A.1.

## Depends on

- [Convergence of Hairer’s renormalized KPZ tree fields](kpz-renormalized-tree-convergence.md)
- [Convergence of the KPZ spatial rough components](kpz-spatial-rough-components.md)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../../singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Proof depends on

- [Convergence of Hairer’s renormalized KPZ tree fields](kpz-renormalized-tree-convergence.md)
- [Convergence of the KPZ spatial rough components](kpz-spatial-rough-components.md)

## Expansion

Record the continuity of the base-to-$\Phi$ map in (28) and the closure of the compatibility conditions (31), (33) in the product topology. Identify the almost-sure $\mathcal X$-valued version of the measurable limit in (34).

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), (28), p. 575, (31), p. 576, (33)–(34) and Definition 2.1, p. 577, §3, pp. 586–587, Theorem 1.1, p. 564, and Appendix A.1, p. 653.
