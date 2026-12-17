# Affine thickness dependence of the tangential strain columns

Let $\omega\subset\mathbb R^2$ be a nonempty bounded connected Lipschitz domain with a smooth symmetric positive-definite metric $a$ up to its boundary. Set $J=(-1/2,1/2)$ and $A=\operatorname{diag}(a^{1/2},1)$. Let $u\in W^{2,2}(\omega;\mathbb R^3)$ satisfy $(\nabla u)^{\mathsf T}\nabla u=a$ almost everywhere. Define its oriented unit normal $n=(\partial_1u\times\partial_2u)/|\partial_1u\times\partial_2u|$ and the rotation field $R=[\partial_1u\ \partial_2u\ n]A^{-1}$. For $v^h\in W^{1,2}(\omega\times J;\mathbb R^3)$, write $\nabla_h v^h=[\partial_1v^h\ \partial_2v^h\ h^{-1}\partial_t v^h]$, with $t\in J$ the rescaled thickness coordinate. Suppose, along a sequence $h\downarrow0$, that $h^{-1}\partial_t v^h\to n$ strongly in $L^2(\omega\times J)$, that measurable rotation fields $R^h:\omega\to\mathrm{SO}(3)$ converge to $R$ strongly in $L^2(\omega)$, and that

$$
G^h=h^{-1}\bigl((R^h)^{\mathsf T}\nabla_h v^h-A\bigr)\rightharpoonup G\quad\text{in }L^2(\omega\times J;\mathbb R^{3\times3}).
$$

Fields on $\omega$ are extended constantly in $t$. Then for each $\alpha\in\{1,2\}$ and almost every $(x',t)$,

$$
G(x',t)e_\alpha=b_\alpha(x')+tR(x')^{\mathsf T}\partial_\alpha n(x'),\qquad b_\alpha(x')=\int_JG(x',s)e_\alpha\,ds,
$$

where $e_\alpha$ is the $\alpha$-th standard basis vector of $\mathbb R^3$ and $\partial_\alpha n$ is a weak derivative. The conclusion concerns only the first two columns of $G$.

## Depends on

- [Target metric and non-Euclidean elastic energy](target-metric-and-non-euclidean-elasticity.md)
- [Non-Euclidean Koiter stretching-and-bending plate functional](non-euclidean-plate-stretching-bending-functional.md)

## Proof depends on

None.

## Sources

- M. Lewicka and M. R. Pakzad, "Scaling laws for non-Euclidean plates and the $W^{2,2}$ isometric immersions of Riemannian metrics", ESAIM: Control, Optimisation and Calculus of Variations 17 (2011), 1158–1173, doi:10.1051/cocv/2010039; arXiv:0907.1857v1, Section 5, steps 2–3 of the proof of Theorem 2.4, equations (5.2)–(5.3), pp. 12–13.
