# Sobolev matrix-field approximation of thin-plate gradients

Let $\omega\subset\mathbb R^2$ be a nonempty bounded connected Lipschitz domain, let $a$ be a smooth symmetric positive-definite metric up to its boundary, and set $\Omega_h=\omega\times(-h/2,h/2)$ for $h>0$. Write $x=(x',x_3)$, $A(x')=\operatorname{diag}(a(x')^{1/2},1)$, and $\mathcal F(x')=\mathrm{SO}(3)A(x')$, where $\mathrm{SO}(3)$ is the group of orthogonal matrices of determinant one. For $z'\in\omega$ and $r\in\{h,2h\}$, set $U_{z',r,h}=(B_r(z')\cap\omega)\times(-h/2,h/2)$, where $B_r(z')$ is the open planar disk of radius $r$, and let $V_{z',r,h}=A(z')U_{z',r,h}$. Assume there are $h_0,K>0$ such that for every $0<h<h_0$, $z'\in\omega$, $r\in\{h,2h\}$, and $v\in W^{1,2}(V_{z',r,h};\mathbb R^3)$, there is $R\in\mathrm{SO}(3)$ with

$$
\|\nabla v-R\|_{L^2(V_{z',r,h})}\le K\|\operatorname{dist}(\nabla v,\mathrm{SO}(3))\|_{L^2(V_{z',r,h})}.
$$

Let $W:\omega\times\mathbb R^{3\times3}\to[0,\infty)$ be a measurable stored-energy density satisfying $W(x',F)\ge c\operatorname{dist}^2(F,\mathcal F(x'))$ for a constant $c>0$, where matrix distances use the Frobenius norm. For $u^h\in W^{1,2}(\Omega_h;\mathbb R^3)$ of finite energy put $E_h(u^h)=h^{-1}\int_{\Omega_h}W(x',\nabla u^h(x))\,dx$. For all sufficiently small $h$ there is a field $Q^h\in W^{1,2}(\omega;\mathbb R^{3\times3})$ satisfying

$$
\frac1h\int_{\Omega_h}|\nabla u^h(x)-Q^h(x')|^2\,dx\le C\bigl(h^2+E_h(u^h)\bigr),\qquad \int_\omega|\nabla'Q^h|^2\,dx'\le C\bigl(1+h^{-2}E_h(u^h)\bigr).
$$

The derivative $\nabla'$ is taken in the two midsurface coordinates. The constant $C$ may depend on $\omega$, $a$, $c$, and $K$, but not on $h$ or $u^h$. The field $Q^h$ is not required to lie in the metric well.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)

## Proof depends on

- [Reduction of metric rigidity to Euclidean rigidity on a transformed domain](frozen-metric-rigidity-reduction.md)

## Sources

- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", ESAIM: Control, Optimisation and Calculus of Variations 17 (2011), 1158–1173, doi:10.1051/cocv/2010039; arXiv:0907.1857v1, Section 4, Lemma 4.1, equations (4.2)–(4.3), pp. 10–11.
