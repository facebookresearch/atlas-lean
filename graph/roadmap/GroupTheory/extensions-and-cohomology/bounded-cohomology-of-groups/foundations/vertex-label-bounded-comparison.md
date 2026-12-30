# The vertex-label map from bounded bar cochains to cover cochains

Let $p\colon \widetilde X\to X$ be a covering map with path-connected, simply connected total space and path-connected base. Let $G$ be its deck group, consisting of homeomorphisms $g$ satisfying $p\circ g=p$. Choose a set $R$ containing exactly one point in each $G$-orbit in $\widetilde X$. For $z\in\widetilde X$, write $a(z)$ for the unique $g\in G$ with $z\in gR$. In each degree $n\ge 0$, define a map from the homogeneous bounded bar cochains of $G$ with trivial real coefficients to $C_b^n(\widetilde X,\mathbb R)$ by sending a bounded function $\varphi\colon G^{n+1}\to\mathbb R$ to the cochain

$$
(T^n\varphi)(s)=\varphi\bigl(a(s(v_0)),\ldots,a(s(v_n))\bigr),
$$

where $s\colon\Delta^n\to\widetilde X$ is a singular $n$-simplex and $v_i$ is the $i$-th coordinate vertex of $\Delta^n$, for $0\le i\le n$. Use the action by precomposition with inverse diagonal left translation on the bar cochains and the action $(g\cdot u)(s)=u(g^{-1}\circ s)$ on the singular cochains. Then $T^\bullet$ is a $G$-equivariant cochain map of operator norm at most $1$ in every degree. It intertwines the augmentations from $\mathbb R$ that send a scalar to the constant cochain of that value in degree zero.

## Depends on

- [Homogeneous bounded bar cochain complex](homogeneous-bounded-bar-complex.md)
- [Bounded Singular Complex](bounded-singular-complex.md)
- [Singular Simplex](singular-simplex.md)
- [Normed and dual group modules](normed-and-dual-group-modules.md)

## Proof depends on

None.

## Sources

- Roberto Frigerio, Bounded Cohomology of Discrete Groups, Mathematical Surveys and Monographs 227, American Mathematical Society (2017), doi:10.1090/surv/227, arXiv:1610.08339v2, Section 5.2, Lemma 5.2, p. 67.
