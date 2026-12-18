# Conservation laws and a priori estimates for smooth Boltzmann solutions

Let $d\ge1$. Suppose $q=q(x,V,\omega)\ge0$ is measurable and locally essentially bounded on $\mathbb{R}^d_x\times\mathbb{R}^d_V\times\mathbb{S}^{d-1}$, depends only on $x$, $|V|$, and $|V\cdot\omega|$, and has polynomial growth in $(x,V)$. Let

$$
f\in C^1\!\big(\mathbb{R}_+;\mathcal{S}(\mathbb{R}^d_x\times\mathbb{R}^d_v)\big)
$$

be a positive solution of the Boltzmann equation, write $f^0(x,v)=f(0,x,v)$, and assume $|\log f|$ has polynomial growth in $(x,v)$ locally uniformly in time. Then, for every $t\ge0$,

$$
\iint f(t,x,v)\,dx\,dv=\iint f^0(x,v)\,dx\,dv,
$$

$$
\iint f(t,x,v)|v|^2\,dx\,dv=\iint f^0(x,v)|v|^2\,dx\,dv,
$$

$$
\iint f(t,x,v)|x-tv|^2\,dx\,dv=\iint f^0(x,v)|x|^2\,dx\,dv,
$$

and

$$
\iint f(t,x,v)\log f(t,x,v)\,dx\,dv
+
\int_0^t\iint e(f)(s,x,v)\,dx\,dv\,ds
=
\iint f^0\log f^0\,dx\,dv.
$$

Consequently,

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

where $c_d$ depends only on $d$.

## Depends on

- [Gérard's Boltzmann collision operator and entropy production](gerard-boltzmann-collision-operator-and-entropy-production.md): the collision map, operator, and entropy-production density

## Proof depends on

None; Gérard proves Eqs. (1.1)–(1.4) from Lemma 1, the weak form (1.9) of the collision operator, obtained by the changes of variables $(v,v_*)\mapsto(v_*,v)$, $(v',v_*')$, and $(v_*',v')$.

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §1, Proposition 1, Corollary 1, and Eqs. (1.1)–(1.7), pp. 262–264, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
