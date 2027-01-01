# Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian

The incompressible Navier–Stokes scaling is posed for renormalized Boltzmann solutions relative to a fixed global Maxwellian.

Let

$$
M(v)=(2\pi)^{-3/2}e^{-|v|^2/2},
\qquad
\varepsilon\,\partial_tF_\varepsilon+v\cdot\nabla_xF_\varepsilon
 =\frac1\varepsilon\mathcal B(F_\varepsilon,F_\varepsilon)
$$

on $\mathbb R_+\times\mathbb R_x^3\times\mathbb R_v^3$, with $F_\varepsilon\to M$ as $|x|\to\infty$, where $\mathcal B$ is the collision integral with kernel $b$ of the linearized-collision page. For measurable $f\ge0$ and $g>0$ on $\mathbb R^3_x\times\mathbb R^3_v$,

$$
H(f\mid g)=\iint\left(f\log\frac fg-f+g\right)\,dv\,dx\in[0,+\infty],
$$

where $f\log(f/g)=0$ at points with $f=0$.

A renormalized solution relative to $M$ is a nonnegative

$$
F_\varepsilon\in C\bigl(\mathbb R_+;L^1_{\mathrm{loc}}(\mathbb R_x^3;L^1(\mathbb R_v^3))\bigr)
$$

with finite $H(F_\varepsilon(t)\mid M)$ for $t>0$ such that, for every $\Gamma\in C^1(\mathbb R_+)$ satisfying $\Gamma(0)=0$ and bounded $(1+z)\Gamma'(z)$,

$$
\Gamma'\!\left(\frac{F_\varepsilon}{M}\right)
\mathcal B(F_\varepsilon,F_\varepsilon)
\in L^1_{\mathrm{loc}}(dt\,dx\,dv),
$$

and, for every $\chi\in C_c^\infty(\mathbb R_+\times\mathbb R_x^3\times\mathbb R_v^3)$,

$$
\begin{aligned}
&\int_0^\infty\!\iint
 \Gamma\!\left(\frac{F_\varepsilon}{M}\right)
 \Bigl(\partial_t\chi+\frac1\varepsilon v\cdot\nabla_x\chi\Bigr)M\,dv\,dx\,dt\\
&\quad+\iint
 \Gamma\!\left(\frac{F_\varepsilon^{\mathrm{in}}}{M}\right)
 \chi(0,x,v)M\,dv\,dx\\
&\quad+\frac1{\varepsilon^2}\int_0^\infty\!\iint
 \Gamma'\!\left(\frac{F_\varepsilon}{M}\right)
 \mathcal B(F_\varepsilon,F_\varepsilon)\chi\,dv\,dx\,dt=0.
\end{aligned}
$$

Such a solution satisfies the *relative-entropy inequality* if, for every $t>0$,

$$
H(F_\varepsilon(t)\mid M)+\frac1{\varepsilon^2}\int_0^t\!\iint D(F_\varepsilon)\,dv\,dx\,ds
 \le H(F_\varepsilon^{\mathrm{in}}\mid M),
$$

where, for nonnegative measurable $f\equiv f(v)$,

$$
D(f)=\frac14\iint\bigl(f'f_1'-ff_1\bigr)
 \log\frac{f'f_1'}{ff_1}\,b(v-v_1,\omega)\,d\sigma_{v,v_1}(\omega)\,dv_1.
$$

Here $(a-b)\log(a/b)$ is extended to $a,b\ge0$ by lower semicontinuity: it is $0$ if $a=b=0$ and $+\infty$ if exactly one of $a$ and $b$ is $0$.

The definition does not impose this inequality; the limit theorems below assume it separately.

## Depends on

- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): the collision integral $\mathcal B$, its kernel $b$, and the measure $d\sigma_{v,v_1}$

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, equations (1.13), (1.15)–(1.19), and (1.21)–(1.22), [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
