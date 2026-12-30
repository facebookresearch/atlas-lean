# The Σ⁰₂-ideals of the complemented degrees below a super pr-sparse degree are traces of degrees

Let $A$ be a [super pr-sparse set](super-pr-sparse-sets.md), $a=\deg^{pr}_m(A)$, and $B(a)$ the [effectively dense $\Sigma^0_2$-Boolean algebra of complemented degrees below $a$](complemented-degrees-below-a-super-pr-sparse-degree.md), so that its [$\Sigma^0_2$-ideals](sigma-n-boolean-algebras-and-their-ideals.md) are sets of degrees. For a degree $x\le a$ in [$\mathbf C^{pr}_m$](primitive-recursive-m-reducibility-and-degrees.md), its *trace* is $I_x=\{z\in B(a):z\le x\}$.

1. For every $\Sigma^0_2$-ideal $I$ of $B(a)$ there is a degree $c_I\le a$ with $I=I_{c_I}$.
2. With the parameter $a$, the lattice $I(B(a))$ of $\Sigma^0_2$-ideals is interpreted in $\mathbf C^{pr}_m$ by the domain formula $x\le a$ and the order formula

    $$
    \varphi_\le(x,y)=\forall z\,\bigl[\exists w\,(z\vee w=a\ \wedge\ z\wedge w=0)\to(z\le x\to z\le y)\bigr].
    $$

    That is, $x\mapsto I_x$ maps $\{x\in\mathbf C^{pr}_m:x\le a\}$ onto $I(B(a))$, and $\varphi_\le(x,y)$ holds exactly when $I_x\subseteq I_y$; two degrees stand for the same ideal when $\varphi_\le$ holds both ways.

The source states item 2 after item 1, its Lemma 4.1, and refers to Downey and Nies for details.

## Depends on

- [Primitive recursive m-reducibility and the primitive recursive m-degrees](primitive-recursive-m-reducibility-and-degrees.md)
- [Super pr-sparse sets](super-pr-sparse-sets.md)
- [Σ⁰ₙ-Boolean algebras, their Σ⁰ₙ-ideals and effective density](sigma-n-boolean-algebras-and-their-ideals.md)
- [The complemented degrees below a super pr-sparse degree form an effectively dense Σ⁰₂-Boolean algebra](complemented-degrees-below-a-super-pr-sparse-degree.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, "Undecidability of the degree structure of primitive recursive $m$-reducibility", *Journal of Logic and Computation* 35(4), article exae074, 2025, doi:10.1093/logcom/exae074; read in arXiv:2311.15253v1, titled "A note on the degree structure of primitive recursive m-reducibility", <https://arxiv.org/abs/2311.15253v1>: Section 4, Lemma 4.1 with its proof (Claims 4.2 to 4.4) and the interpretation stated after it.
