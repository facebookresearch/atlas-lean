# DiPerna–Lions truncated Boltzmann approximations

Let $d\ge1$. Let $q=q(V,\omega)\ge0$ be locally integrable on $\mathbb{R}^d\times\mathbb{S}^{d-1}$ and depend only on $|V|$ and $|V\cdot\omega|$. Define

$$
A(V)=\int_{\mathbb{S}^{d-1}}q(V,\omega)\,d\omega.
$$

Assume that $A\in L^\infty_{\mathrm{loc}}(\mathbb{R}^d)$ and that, for every $R>0$,

$$
\frac{1}{1+|v|^2}
\int_{|v_*|\le R}A(v-v_*)\,dv_*
\longrightarrow 0
\qquad\text{as }|v|\to\infty.
$$

Let $f^0\ge0$ have finite weighted mass and absolute entropy,

$$
\iint f^0(1+|x|^2+|v|^2)\,dx\,dv<\infty,
\qquad
\iint f^0|\log f^0|\,dx\,dv<\infty.
$$

There are nonnegative kernels, each depending only on $|V|$ and $|V\cdot\omega|$,

$$
q_n \in C_c^\infty(\mathbb{R}^d \times \mathbb{S}^{d-1}),
$$

positive numbers $\delta_n\downarrow0$, strictly positive Schwartz functions $f_n^0$, and constants $\mu_n>0$ such that $q_n\to q$ almost everywhere,

$$
f_n^0(x,v)\ge \mu_n e^{-|x|^2-|v|^2},
$$

$f_n^0\to f^0$ in $L^1$, and the weighted-mass and absolute-entropy integrals of $f_n^0$ converge to those of $f^0$. If

$$
A_n(V)=\int_{\mathbb{S}^{d-1}}q_n(V,\omega)\,d\omega,
$$

then the two kernel conditions hold uniformly in $n$: for every $R>0$,

$$
\sup_n\|A_n\|_{L^\infty(B_R)}<\infty
$$

and

$$
\sup_n\frac{1}{1+|v|^2}
\int_{|v_*|\le R}A_n(v-v_*)\,dv_*
\longrightarrow0
\qquad\text{as }|v|\to\infty.
$$

Write $T=\partial_t+v\cdot\nabla_x$. Write $\overline{Q}_n$ for the collision operator with kernel $q_n$ and define

$$
Q^n(g,g)
= \left(1 + \delta_n \int_{\mathbb{R}^d} g(t,x,w)\,dw\right)^{-1}
  \overline{Q}_n(g,g).
$$

Then there is a unique solution $f_n$ of

$$
Tf_n = Q^n(f_n,f_n),
\qquad
f_n(0,x,v) = f_n^0(x,v).
$$

in the class of Proposition 1: $f_n$ is positive, lies in $C^1(\mathbb{R}_+; \mathcal{S}(\mathbb{R}^d\times\mathbb{R}^d))$, and $|\log f_n|$ has polynomial growth in $(x,v)$ locally uniformly in $t$.

For every $\theta > 0$, these solutions obey the uniform bounds

$$
\sup_n\sup_{0\le t\le\theta}
\iint f_n(t,x,v)(1+|x|^2+|v|^2)\,dx\,dv < \infty,
$$

$$
\sup_n\sup_{0\le t\le\theta}
\iint f_n(t,x,v)|\log f_n(t,x,v)|\,dx\,dv < \infty,
$$

and

$$
\sup_n \int_0^\infty\iint e_n(f_n)(t,x,v)\,dx\,dv\,dt < \infty,
$$

where the nonnegative entropy-production density is

$$
e_n(f_n)
= \frac{1}{4}\left(1+\delta_n\int f_n\,dv\right)^{-1}
\iint
\left(f_n'f_{n*}'-f_nf_{n*}\right)
\log\!\left(\frac{f_n'f_{n*}'}{f_nf_{n*}}\right)
q_n(v-v_*,\omega)\,dv_*\,d\omega.
$$

## Depends on

- [Gérard's Boltzmann collision operator and entropy production](gerard-boltzmann-collision-operator-and-entropy-production.md): the collision operator, collision frequency, and entropy-production density

## Proof depends on

- [Conservation laws and a priori estimates for smooth Boltzmann solutions](diperna-lions-conservation-laws-and-apriori-estimates.md): Proposition 1 and Corollary 1 applied to the normalized truncated kernel, which may depend on $(t,x)$ through $\int f_n\,dv$

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §3, Proposition 3 and Eqs. (3.1)–(3.7), pp. 266–267, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
