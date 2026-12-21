# Gérard's Boltzmann collision operator and entropy production

Let $d\ge 1$. For $v,v_*\in\mathbb{R}^d$, set $V=v-v_*$. Given $\omega\in\mathbb{S}^{d-1}$, define the post-collisional velocities

$$
v'=v-(V\cdot\omega)\omega,
\qquad
v_*'=v_*+(V\cdot\omega)\omega.
$$

Let $q=q(x,V,\omega)\ge 0$ be measurable and depend only on $x$, $|V|$, and $|V\cdot\omega|$. When $q$ is independent of $x$, suppress that argument. For a nonnegative phase-space density $f=f(t,x,v)$, write

$$
f_*=f(t,x,v_*),
\qquad
f'=f(t,x,v'),
\qquad
f_*'=f(t,x,v_*').
$$

Define the collision frequency, gain term, and loss term by

$$
A(x,V)=\int_{\mathbb{S}^{d-1}}q(x,V,\omega)\,d\omega,
$$

$$
Q^+(f,f)(t,x,v)
=
\int_{\mathbb{R}^d\times\mathbb{S}^{d-1}}
q(x,v-v_*,\omega)f'f_*'\,dv_*\,d\omega,
$$

and

$$
Q^-(f,f)(t,x,v)
=
\int_{\mathbb{R}^d\times\mathbb{S}^{d-1}}
q(x,v-v_*,\omega)ff_*\,dv_*\,d\omega
=f(t,x,v)(A(x,\cdot)*_vf(t,x,\cdot))(v).
$$

Whenever one of $Q^+(f,f)$ and $Q^-(f,f)$ is finite almost everywhere, define

$$
Q(f,f)=Q^+(f,f)-Q^-(f,f).
$$

The entropy-production density is

$$
e(f)(t,x,v)
=
\frac14
\int_{\mathbb{R}^d\times\mathbb{S}^{d-1}}
(f'f_*'-ff_*)
\log\!\left(\frac{f'f_*'}{ff_*}\right)
q(x,v-v_*,\omega)\,dv_*\,d\omega.
$$

It is nonnegative wherever it is defined.

## Depends on

None.

## Proof depends on

None; these are definitions, and nonnegativity follows from $(a-b)\log(a/b)\ge0$ for $a,b>0$.

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, Eqs. (0.3)–(0.5), (1.5), (2.1), (2.4), and (2.5), pp. 257–258, 262, and 264, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
