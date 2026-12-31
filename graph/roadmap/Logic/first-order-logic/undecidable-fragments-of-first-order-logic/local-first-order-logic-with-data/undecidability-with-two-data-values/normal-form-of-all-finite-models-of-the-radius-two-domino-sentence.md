# Normal form of all finite models of the radius-two domino sentence

Let $\mathcal D=(D,D_H,D_V)$ be a finite domino system with horizontal and vertical tile relations $D_H,D_V\subseteq D\times D$. Write $\varphi_{\mathcal D}$ for its [radius-2 sentence](radius-2-domino-sentence.md). It uses a unary predicate for each tile and three further predicates $\mathsf h,\mathsf v,\mathsf d$.

Consider a finite nonempty set of nodes with these predicates and two data maps $f_1,f_2$ to $\mathbb N$. The allowed data comparisons are $f_i(x)=f_j(y)$ for $(i,j)\in\{(1,1),(2,2),(1,2)\}$. In the [radius-two view](radius-2-view-with-one-diagonal-comparison.md) at $x$, the visible nodes $y$ are precisely those with

$$
f_1(y)=f_1(x)\quad\text{or}\quad f_2(y)=f_1(x)\quad\text{or}\quad f_2(y)=f_2(x).
$$

Both positions of every such $y$ retain their original values.

Let $P$ be the set of first values $f_1(x)$. The structure satisfies $\varphi_{\mathcal D}$ if and only if it has the following form. There are commuting permutations $H,V$ of $P$ and a tile map $t:P\to D$ such that, for every $p\in P$,

$$
(t(p),t(H(p)))\in D_H,\qquad (t(p),t(V(p)))\in D_V.
$$

For each $p$ the nodes with first value $p$ consist of a positive finite number of copies of each of the three types

$$
(p,H(p),\mathsf h),\qquad (p,V(p),\mathsf v),\qquad (p,V(H(p)),\mathsf d).
$$

Each triple lists the first value, second value and sole direction label. Its only tile label is $t(p)$. The multiplicity of each type at each source may be any positive integer. Copies are distinct nodes, and the three labels still require separate nodes when targets coincide. Fixed points and multiple orbits are allowed. If $D$ is empty there is no model.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)
- [Domino systems on square tori](../../../../modal-logic/undecidable-modal-logics/elementary-modal-logics/square-torus-domino-tiling.md)
- [The radius-2 sentence of a domino system](radius-2-domino-sentence.md)

## Proof depends on

- [The 2-view of a node with one diagonal comparison](radius-2-view-with-one-diagonal-comparison.md): a witness ending at the second value of the anchor has both positions visible, even if its first value differs from the anchor's.
- [An injective map from a finite set to itself is surjective](../../../../../SetTheory/finite-sets/injective-self-map-finite-set-surjective.md): apply to a choice of one predecessor for each first value, separately for the horizontal and vertical directions.

## Sources

The normal form and the visibility argument are derived here. For the undecidability of the underlying satisfiability problem only:

- B. Bollig, A. Sangnier and O. Stietel, *On the Satisfiability of Local First-Order Logics with Data*, Logical Methods in Computer Science 20(3) (2024), paper 1, 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>, Section 3.2.3, Theorem 3.30 (not read; unverified).
