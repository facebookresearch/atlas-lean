# DiPerna–Lions global existence of renormalized Boltzmann solutions

Let $d\ge1$. Let $q=q(V,\omega)\ge0$ be locally integrable on $\mathbb{R}^d\times\mathbb{S}^{d-1}$ and depend only on $|V|$ and $|V\cdot\omega|$. Define

$$
A(V)=\int_{\mathbb{S}^{d-1}}q(V,\omega)\,d\omega.
$$

Assume that

$$
A\in L^\infty_{\mathrm{loc}}(\mathbb{R}^d)
$$

and, for every $R>0$,

$$
\frac{1}{1+|v|^2}
\int_{|v_*|\le R}A(v-v_*)\,dv_*
\longrightarrow0
\qquad\text{as }|v|\to\infty.
$$

Let $f^0\ge0$ satisfy

$$
\iint_{\mathbb{R}^d\times\mathbb{R}^d}
f^0(x,v)(1+|x|^2+|v|^2)\,dx\,dv<\infty
$$

and

$$
\iint_{\mathbb{R}^d\times\mathbb{R}^d}
f^0(x,v)|\log f^0(x,v)|\,dx\,dv<\infty.
$$

Then there exists a nonnegative renormalized solution

$$
f\in C\big(\mathbb{R}_+;L^1(\mathbb{R}^d_x\times\mathbb{R}^d_v)\big)
$$

of the inhomogeneous Boltzmann equation with $f(0)=f^0$. For every $t\ge0$, mass is conserved,

$$
\iint f(t,x,v)\,dx\,dv=\iint f^0(x,v)\,dx\,dv,
$$

and kinetic energy satisfies

$$
\iint f(t,x,v)|v|^2\,dx\,dv
\le
\iint f^0(x,v)|v|^2\,dx\,dv.
$$

The solution also obeys

$$
\iint f(t,x,v)(1+|x|^2+|v|^2)\,dx\,dv
\le
\iint f^0(x,v)\big(1+2|x|^2+(2t^2+1)|v|^2\big)\,dx\,dv,
$$

and

$$
\iint f(t,x,v)|\log f(t,x,v)|\,dx\,dv
+
\int_0^\infty\iint e(f)(s,x,v)\,dx\,dv\,ds
\le
\iint f^0\big(|\log f^0|+2|x|^2+2|v|^2\big)\,dx\,dv+c_d,
$$

where $e(f)\ge0$ is the entropy-production density and $c_d$ depends only on $d$.

## Depends on

- [Gérard's Boltzmann collision operator and entropy production](gerard-boltzmann-collision-operator-and-entropy-production.md): the general-dimensional collision operator, collision frequency, and entropy-production density
- [Renormalized solutions of the inhomogeneous Boltzmann equation](diperna-lions-renormalized-solution-definition.md): the solution concept

## Proof depends on

- [Conservation laws and a priori estimates for smooth Boltzmann solutions](diperna-lions-conservation-laws-and-apriori-estimates.md): the identities and estimates inherited from the smooth approximations
- [DiPerna–Lions truncated Boltzmann approximations](diperna-lions-truncated-boltzmann-approximations.md): global smooth approximations with uniform physical bounds
- [Weak $L^1$ compactness of the DiPerna–Lions approximations](diperna-lions-weak-l1-compactness.md): extraction of a weakly convergent subsequence
- [Weak compactness of normalized Boltzmann gain and loss terms](diperna-lions-collision-terms-weak-compactness.md): compactness of the renormalized collision terms
- [Golse–Lions–Perthame–Sentis velocity-averaging compactness](golse-lions-perthame-sentis-velocity-averaging.md): compactness of velocity averages for fixed renormalizations
- [Velocity averaging for renormalized approximations](diperna-lions-renormalized-velocity-averaging.md): strong compactness of velocity averages
- [Weak–strong convergence of the Boltzmann collision averages](diperna-lions-weak-strong-collision-limit.md): passage to the averaged collision-operator limit
- [Passage to the integral Boltzmann equation](diperna-lions-integral-boltzmann-limit.md): identification of the limiting gain and loss terms and the renormalized equation
- [Tempered Boltzmann solutions and the renormalized-solution bridge](diperna-lions-tempered-renormalized-solution-bridge.md): passage from the integral equation to the full renormalized formulation

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §2.1, Eqs. (2.1)–(2.3), §2.3, the theorem on p. 266, Corollary 1 and Eqs. (1.6)–(1.7) on p. 262, and §7.5 on p. 276, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
- R. J. DiPerna and P.-L. Lions, "On the Cauchy problem for Boltzmann equations: Global existence and weak stability", *Annals of Mathematics* 130 (1989), 321–366, the original existence and weak-stability theorem, [doi:10.2307/1971423](https://doi.org/10.2307/1971423).
- C. Villani, "A review of mathematical topics in collisional kinetic theory", in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland, 2002, Chapter 1, §5.6, and Chapter 2, §3, Theorem 5 and Corollary 5.1, [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0).
