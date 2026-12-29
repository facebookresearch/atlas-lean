# Linearized collision operator, Burnett functions, and transport coefficients

For the collision convention used by Golse–Saint-Raymond, the post-collision velocities and angular measure are

$$
v'=v-(v-v_1)\cdot\omega\,\omega,
\qquad
v_1'=v_1+(v-v_1)\cdot\omega\,\omega,
\qquad
d\sigma_{v,v_1}(\omega)=|\cos(v-v_1,\omega)|\,d\omega,
$$

where $\int_{S^2}d\omega=2$. The collision kernel $b\equiv b(z,\omega)$ is an almost-everywhere positive measurable function on $\mathbb R^3\times S^2$ with

$$
b(v-v_1,\omega)=b(v_1-v,\omega)=b(v'-v_1',\omega)
$$

for almost every $(v,v_1,\omega)$. It is also invariant under simultaneous rotations,

$$
b(Rz,R\omega)=b(z,\omega)
\qquad(R\in SO(3))
$$

for almost every $(z,\omega)$, which makes viscosity and heat conduction scalar. The Boltzmann collision integral is

$$
\mathcal B(F,F)(v)=\iint_{\mathbb R^3\times S^2}
 \bigl(F(v')F(v_1')-F(v)F(v_1)\bigr)
 b(v-v_1,\omega)\,d\sigma_{v,v_1}(\omega)\,dv_1.
$$

Let $M(v)=(2\pi)^{-3/2}e^{-|v|^2/2}$ and normalize

$$
d\mu=b(v-v_1,\omega)d\sigma_{v,v_1}(\omega)M_1\,dv_1M\,dv
$$

to have mass one. Assume **(H1)**:

$$
\frac1{b_\infty}\le b(z,\omega)\le b_\infty
$$

for some $b_\infty>0$. With $\langle f\rangle=\int fM\,dv$, define

$$
\mathcal Lg
 =\iint(g+g_1-g'-g_1')b(v-v_1,\omega)\,d\sigma_{v,v_1}(\omega)M_1\,dv_1
$$

and

$$
\mathcal Q(f,g)
 =\frac12\iint
 \bigl(f'g_1'+g'f_1'-fg_1-gf_1\bigr)
 b(v-v_1,\omega)\,d\sigma_{v,v_1}(\omega)M_1\,dv_1.
$$

Then $\mathcal L$ is bounded, nonnegative, self-adjoint, and Fredholm on $L^2(M\,dv)$, with

$$
\ker\mathcal L=\operatorname{span}\{1,v_1,v_2,v_3,|v|^2\}.
$$

For $1\le p\le\infty$, $\mathcal Q$ is a continuous symmetric bilinear map on $L^p(M\,dv)$, and

$$
\mathcal Q(g,g)=\frac12\mathcal L(g^2)
\qquad(g\in\ker\mathcal L).
$$

There are unique $A,B\in(\ker\mathcal L)^\perp$ satisfying

$$
\mathcal LA=v^{\otimes2}-\frac13|v|^2I,
\qquad
\mathcal LB=\frac12v(|v|^2-5).
$$

Assume in addition **(H2)**: $(|A(v)|+|B(v)|)/(1+|v|^p)$ is bounded for some $p\ge0$. The transport coefficients are

$$
\nu=\frac1{10}\langle A:\mathcal LA\rangle,
\qquad
\kappa=\frac2{15}\langle B\cdot\mathcal LB\rangle.
$$

## Depends on

None.

## Proof depends on

- [Classification of elastic collision invariants](../boltzmann-theory-and-chapman-enskog/classification-of-elastic-collision-invariants.md): the nullspace of $\mathcal L$

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, equations (1.2)–(1.6), (1.9), and (1.36)–(1.43), assumptions (H1)–(H2), and Propositions 1.4–1.5, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
