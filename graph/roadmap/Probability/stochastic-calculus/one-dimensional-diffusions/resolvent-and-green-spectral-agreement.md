# Resolvents, Green functions and spectral expansions

This page records two cited ingredients for a regular diffusion on $(0, 1)$ killed on reaching $0$ or $1$, with both endpoints accessible, finite mean absorption time and the discrete spectral expansion stated below, and states their agreement as its own target in the Expansion.

First, the spectral representation of the transition density: for such a diffusion, Song and Steinrücken (2012, equation (5)) write the killed transition density as $q_t(x, y) = \sum_{n \ge 1}e^{-\Lambda_nt}\pi(y)B_n(x)B_n(y)/\langle B_n, B_n\rangle_\pi$, with $\pi$ the speed density in their normalization, eigenvalues $0 < \Lambda_1 < \Lambda_2 < \cdots$ and eigenfunctions $B_n$ of the backward generator. For the neutral Wright–Fisher diffusion without mutation, $B_n(x) = x(1 - x)C_{n - 1}^{(3/2)}(1 - 2x)$ in Gegenbauer polynomials with $\Lambda_n = n(n + 1)/2$ for $n \ge 1$ (Song and Steinrücken 2012, section on genic selection; Griffiths, Jenkins and Spanò 2018, equation (4) of the arXiv version).

Second, the closed-form Green's function of Karlin and Taylor (1981, Chapter 15), as stated in Durrett (2008, Theorem 7.16, equation (7.34), and Example 7.23, equation (7.43)): for such a diffusion with generator $\frac12\sigma^2(x)f'' + \mu(x)f'$ with scale function $S$ and speed density $m = 2/(\sigma^2S')$, $G(x, y) = \frac{S(\min(x,y)) - S(0)}{S(1) - S(0)}(S(1) - S(\max(x,y)))\,m(y)$, so that $E_x\int_0^\tau g(X_t)\,dt = \int_0^1G(x, y)g(y)\,dy$ for bounded Borel $g$, with $\tau$ the absorption time; for the neutral Wright–Fisher diffusion without mutation, $G(x, y) = 2\min(x, y)(1 - \max(x, y))/(y(1 - y))$.

## Depends on


- [Dirichlet Green's function of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/green-function.md)
- [Neutral Wright–Fisher Green's function](../../../Biology/population-genetics/diffusion-theory/sojourn-times-of-the-wright-fisher-diffusion/neutral-green.md)
- [Scale function of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function.md)
- [Speed density of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/scale-and-speed-of-one-dimensional-diffusions/speed-density.md)
- [Killed transition kernel of the neutral Wright–Fisher diffusion](neutral-wright-fisher-killed-kernel.md)

## Expansion

1. Specify the killed semigroup for a diffusion on $(0,1)$ with these properties and justify its representation by the transition law restricted to paths surviving through time $t$. Establish the spectral representation of its Lebesgue transition density in Song and Steinrücken (2012), equation (5), including the generator domain and the hypotheses giving $0<\Lambda_1<\Lambda_2<\cdots$ for the eigenvalues of $-L$. For the neutral Wright–Fisher diffusion, use the mutation h-transform to transfer the recurrent-mutation Jacobi expansion of Griffiths, Jenkins and Spanò, Section 2.1, equations (2)–(3), to the killed kernel. Justify the continuous interior density version of equation (4) for $t>0$, its normalization, and the identification of the full Dirichlet eigenpair family with $B_n(x)=x(1-x)C_{n-1}^{(3/2)}(1-2x)$ and $\Lambda_n=n(n+1)/2$ for $n\ge1$.

2. For fixed $x,y\in(0,1)$, assume $\sum_{n\ge1}|B_n(x)B_n(y)|/(\Lambda_n\langle B_n,B_n\rangle_\pi)<\infty$. Use $\int_0^\infty e^{-\Lambda_n t}\,dt=1/\Lambda_n$ to justify exchanging the sum with the time integral. For every $\lambda\ge0$, obtain $\int_0^\infty e^{-\lambda t}q_t(x,y)\,dt=\pi(y)\sum_{n\ge1}B_n(x)B_n(y)/((\lambda+\Lambda_n)\langle B_n,B_n\rangle_\pi)$. Justify the operator identification with $(\lambda-L)^{-1}$, including the inverse at $\lambda=0$ in the chosen operator setting.

3. At $\lambda=0$, using that both endpoints are accessible and the mean absorption time is finite, justify $\int_0^\infty\int_0^1 q_t(x,y)g(y)\,dy\,dt=\mathbb E_x\int_0^\tau g(X_t)\,dt$ for bounded Borel $g$, first for nonnegative $g$ and then using integrability for signed $g$. Use uniqueness of the occupation measure's Lebesgue density to identify the time-integrated kernel with the closed-form $G(x,y)$ for almost every $y$ at fixed $x$. In the neutral Wright–Fisher case, this yields the Gegenbauer series for $2\min(x,y)(1-\max(x,y))/(y(1-y))$ with the same almost-everywhere interpretation.

4. Prove the absolute summability in item 2 for every fixed pair of interior points in the neutral Wright–Fisher case, using interior bounds for Gegenbauer polynomials on $(-1,1)$ and the spectral normalization.

## Proof depends on

- [Mutation h-transform of the killed neutral Wright–Fisher kernel](neutral-wf-mutation-h-transform.md)

## Sources

- Y. S. Song and M. Steinrücken, A simple method for finding explicit analytic transition densities of diffusion processes with general diploid selection, Genetics 190 (2012), 1117–1129, Background, equation (5), and the section on genic selection. <https://doi.org/10.1534/genetics.111.136929>
- R. C. Griffiths, P. A. Jenkins and D. Spanò, Wright–Fisher diffusion bridges, Theor. Popul. Biol. 122 (2018), 67–77; Section 2 and equation (4) in the numbering of the arXiv version, arXiv:1703.00208v3. <https://doi.org/10.1016/j.tpb.2017.09.005>
- S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes*, Academic Press, New York (1981), Chapter 15 (the Green's function in terms of the scale function and speed density).
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer, New York (2008), Theorem 7.16, equation (7.34), and Example 7.23, equation (7.43).
