# The structure decoded from a labelled Cartesian frame

Let $T \subseteq \mathbb R^n$, $n \ge 1$, with [affine betweenness](affine-betweenness-structures.md) $\beta$. Write $\beta^*$ for strict betweenness. For a [Wang tile](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t$ with natural-number colours in top, right, bottom, left order, let $P_t$ be its unary tile symbol. Use the convention of a fixed computable injection $t \mapsto N(t)$ into the positive integers. Let $S$ be a nonempty finite set of tile symbols.

**Grid and labels.** The grid $G$ has domain $\mathbb N^2$ and relations

$$
H=\{((i,j),(i+1,j)):i,j\in\mathbb N\},\qquad
V=\{((i,j),(i,j+1)):i,j\in\mathbb N\}.
$$

A *supergrid* is a $\{H,V\}$-structure containing $G$ as a substructure: its domain contains $\mathbb N^2$ and its relations restrict there to the displayed ones. An *$S$-labelling* adds the predicates in $S$, with exactly one true at each point of the structure being labelled. No matching of adjacent colours is required.

**Frame.** In $C=(T,\beta,P,p_0,p_x,p_y)$ the three named points belong to $P\subseteq T$ and are noncollinear. For $a\in\{x,y\}$, let $Q_a$ consist of the points of $P$ on the line through $p_0,p_a$ other than $p_a$. Each $Q_a$ is an [ω-like sequence](omega-like-sequences-in-euclidean-space-are-copies-of-the-naturals.md) with zero-point $p_0$, and $\beta(p_0,s,p_a)$ holds for every $s\in Q_a$.

For each $(p,q)\in Q_x\times Q_y$, the lines in $T$ through $p,p_y$ and through $q,p_x$ must meet. Denote their intersection point by $c(p,q)$. These are the Cartesian frame conditions. The frame is *$S$-labelled* when, for every successor pair $(p,p')$ in $Q_x$ and every successor pair $(q,q')$ in $Q_y$, the number of points of $P$ strictly between $c(p,q)$ and $c(p',q')$ belongs to $\{N(t):P_t\in S\}$.

**Decoding.** For such a frame, the structure $\mathcal D_C$ has vocabulary $\{H,V\}\cup S$. Its domain $D_C$ consists of the points satisfying the following formula in $C$, with all quantifiers ranging over $T$:

$$
\begin{aligned}
D(u)\;:={}&\exists x\,\exists y\,\bigl(P(x)\land P(y)\land \beta^*(p_0,x,p_x)\land\beta^*(p_0,y,p_y)\\
 &\qquad\qquad\land\beta^*(x,u,p_y)\land\beta^*(y,u,p_x)\bigr)\\
 &{}\lor\bigl(u\ne p_x\land u\ne p_y\land P(u)\land(\beta(p_0,u,p_x)\lor\beta(p_0,u,p_y))\bigr).
\end{aligned}
$$

On $D_C\times D_C$ the binary relations $H,V$ are given by the formulas $h,v$ below. Here $A(u,w)$ abbreviates $\forall r\,(\beta^*(u,r,w)\to\neg D(r))$.

$$
\begin{aligned}
h(u,w)&\;:=\exists x\,(\beta(p_0,x,p_y)\land\beta(x,u,w)\land\beta^*(u,w,p_x)\land A(u,w)),\\
v(u,w)&\;:=\exists x\,(\beta(p_0,x,p_x)\land\beta(x,u,w)\land\beta^*(u,w,p_y)\land A(u,w)).
\end{aligned}
$$

Write $\Delta(u,z)$ for $\exists w\,(D(w)\land h(u,w)\land v(w,z))$. For $P_t\in S$, its interpretation in $\mathcal D_C$ is the set of $u\in D_C$ satisfying

$$
\exists z\,\exists^{=N(t)}x\,\bigl(D(z)\land\Delta(u,z)\land P(x)\land\beta^*(u,x,z)\bigr),
$$

where $\exists^{=m}x$ requires exactly $m$ distinct witnesses.

## Depends on

- [Interpreting a first-order language](../first-order-structures-and-their-theories/first-order-structures/interpreting-a-first-order-language.md)
- [Affine betweenness structures](affine-betweenness-structures.md)
- [ω-like sequences in Euclidean space are copies of the naturals](omega-like-sequences-in-euclidean-space-are-copies-of-the-naturals.md)
- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, *Undecidable First-Order Theories of Affine Geometries*, Logical Methods in Computer Science 9(4:26), 2013, [arXiv:1310.8200v3](https://arxiv.org/abs/1310.8200v3), §§2.2–2.4 (grid, supergrids, betweenness and tile symbols), §4.1, opening of §4.2 and Definitions 4.8–4.11 (axes, intersections and labels), p. 15 after Lemma 4.12 (labellings), proof of Lemma 4.13, pp. 15–16 (formulas and the structure $\mathcal D_C$).
