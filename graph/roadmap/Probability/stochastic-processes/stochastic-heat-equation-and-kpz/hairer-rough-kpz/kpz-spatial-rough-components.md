# Convergence of the KPZ spatial rough components

Use [Hairer’s periodic Fourier cutoff](periodic-kpz-fourier-cutoff.md) and the circle heat semigroup $P_t=e^{t\partial_x^2}$. Define stationary mean-zero fields using $D=\partial_t-\partial_x^2$ and spatial averaging $\Pi_0$:

$$
\begin{aligned}
DX_\varepsilon&=\Pi_0^\perp\xi_\varepsilon,&
DA_\varepsilon&=\Pi_0^\perp(\partial_xX_\varepsilon)^2,\\
DB_\varepsilon&=\Pi_0^\perp(\partial_xX_\varepsilon\,\partial_xA_\varepsilon),&
DC_\varepsilon&=\Pi_0^\perp(\partial_xX_\varepsilon\,\partial_xB_\varepsilon).
\end{aligned}
$$

Here $A_\varepsilon,B_\varepsilon,C_\varepsilon$ are fields, not the numerical counterterms. Put $\Phi_\varepsilon(t)=\int_{-\infty}^tP_{t-s}\partial_x^2X_\varepsilon(s)\,ds$ and use $\delta f(x,y)=f(y)-f(x)$. For each $t$ form

$$
\begin{aligned}
\mathbb Y_{\varepsilon,t}(x,y)&=\int_x^y\delta\Phi_{\varepsilon,t}(x,z)\,dX_{\varepsilon,t}(z),\\
R_{\varepsilon,t}(x,y)&=\delta(\partial_x C_{\varepsilon,t})(x,y)-\partial_xB_{\varepsilon,t}(x)\delta\Phi_{\varepsilon,t}(x,y).
\end{aligned}
$$

For each $0<\delta<1$, both components converge in probability in $C(\mathbb R,C_2^{1-\delta})$, with compact-time convergence. Here $C_2^\alpha$ uses the diagonal Hölder seminorm $\sup_{x\ne y}|F(x,y)|/|y-x|^\alpha$ and the supremum norm, closing the smooth functions as in (14). Use Hairer’s circle convention for two-point functions: they vanish on the diagonal, are invariant under simultaneous translation by $2\pi$, and translating the second argument by $2\pi$ adds a constant in the spatial arguments. The arc from $x$ to $y$ uses $x\in[0,2\pi)$ and $y\in[x,x+2\pi)$. The limit cross-area satisfies the same increment relation as the smooth cross-areas:

$$
\mathbb Y_t(x,z)-\mathbb Y_t(x,y)-\mathbb Y_t(y,z)=\delta\Phi_t(x,y)\,\delta X_t(y,z),
$$

on ordered lifted arcs, with $X$ and $\Phi$ the limits of the corresponding linear fields.

## Depends on

- [Hairer’s periodic KPZ normalization and Fourier cutoff](periodic-kpz-fourier-cutoff.md)

## Proof depends on

- [Integration of controlled spatial rough paths](controlled-spatial-rough-integration.md)
- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](../../singular-spdes/mild-and-variational-spdes/wiener-chaos-and-wick-powers-of-gaussian-fields.md)

## Expansion

Record the low-order nonzero Fourier mode estimates used in §7, the renormalized auxiliary area (131) and its moment bounds (133), and the rough heat-convolution estimate giving (137). For the cross-area, record the fixed-time Gaussian decomposition and the time-increment estimates in the proof of Proposition 7.9. Do not substitute convergence of the auxiliary area in (131) for the moment bounds that §7 proves for it.

## Sources

- M. Hairer, *Solving the KPZ equation*, Ann. of Math. (2) 178 (2013), 559–664, [journal version](https://doi.org/10.4007/annals.2013.178.2.4), (14), p. 570, (15), p. 571, (27)–(31), pp. 575–576, (33), p. 577 and periodic convention in §3, pp. 586–587; Theorem 7.2, pp. 642–643, and Proposition 7.9, pp. 651–652.
