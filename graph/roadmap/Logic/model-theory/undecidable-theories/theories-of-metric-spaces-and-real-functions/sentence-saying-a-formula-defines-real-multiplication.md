# A sentence saying that a formula defines the multiplication of real numbers

Let $\mathcal L$ be a many-sorted first-order language, in the sense of [typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md), with a sort $R$ carrying a constant $1$, a function $+$ and a relation $\lt$, and let $\mu(x, y, z)$ be an $\mathcal L$-formula with three free variables of sort $R$. Write $\mathrm{Mult}$ for the $\mathcal L$-sentence that is the conjunction of the following six sentences, in which $0$ abbreviates the scalar $u$ with $u + u = u$ and an inequality $|a - b| \lt c$ abbreviates $a \lt b + c \wedge b \lt a + c$:

- for all $x, y$ there is exactly one $z$ with $\mu(x, y, z)$;
- for all $x, y, z$, $\mu(x, y, z)$ implies $\mu(y, x, z)$;
- for all $y, z$, $\mu(0, y, z)$ holds exactly when $z = 0$;
- for all $y, z$, $\mu(1, y, z)$ holds exactly when $z = y$;
- for all $x_1, x_2, y, z_1, z_2$, $\mu(x_1, y, z_1)$ and $\mu(x_2, y, z_2)$ imply $\mu(x_1 + x_2, y, z_1 + z_2)$;
- for all $x, y, z$ with $\mu(x, y, z)$ and all $\varepsilon \gt 0$ there is $\delta \gt 0$ such that $|z - z'| \lt \varepsilon$ for all $x', z'$ with $|x - x'| \lt \delta$ and $\mu(x', y, z')$.

Then in every $\mathcal L$-structure in which $R$ with $+$ and $\lt$ is the ordered group $(\mathbb R, +, \lt)$ and the constant $1$ denotes the number $1$, the sentence $\mathrm{Mult}$ holds exactly when $\mu(x, y, z)$ holds for precisely those triples of real numbers with $z = xy$.

## Depends on

- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)

## Proof depends on

- [The rationals embed densely into the real line](../../../../Topology/ordered-topological-spaces/the-rational-numbers-as-a-dense-subspace-of-the/the-rationals-embed-densely-into-the-real-line.md)
- [Continuous maps into a Hausdorff space that agree on a dense set are equal](../../../../Topology/general-topology/hausdorff-separation/continuous-maps-agree-on-dense.md)
- [Joint continuity of multiplication](../../../../Topology/topological-groups/topological-monoids/joint-continuity-of-multiplication.md)

## Expansion

A good expansion adds a page for the agreement, at every rational number $x$, of an additive function $f\colon \mathbb R \to \mathbb R$ with the function $x \mapsto f(1)\,x$.

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §3.3, the sentence Mult and the argument following it, pp. 27–28. <https://arxiv.org/abs/0904.3482v3>
