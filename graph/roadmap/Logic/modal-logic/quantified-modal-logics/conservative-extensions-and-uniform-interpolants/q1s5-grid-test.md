# The Q¹S5 grid test detects infinite paths or failures of confluence

**Lemma (Kurucz, Wolter and Zakharyaschev, Section 5, (c1)–(c2)).** Let $\mathcal M=(W,D,I)$ be a $\mathsf{Q^1S5}$ model with unary predicates $g,x,y,z_{\rightarrow},z_{\uparrow}$ and a starting grid point $(w_0,d_0)\in g^{\mathcal M}$. Use the [grid relations](q1s5-tiling-grid-relations.md) $R_h^{\mathcal M},R_v^{\mathcal M}$ and their associated modalities. A grid point is confluent if, for every horizontal successor $u_h$ and every vertical successor $u_v$ of that point, some grid point is both a vertical successor of $u_h$ and a horizontal successor of $u_v$.

Take unary predicates $q$ and $s$ distinct from each other and from $g,x,y,z_{\rightarrow},z_{\uparrow}$. Let $\Box\forall$ assert its scope at every world–individual pair in $W\times D$, and set

$$
\psi=q\land\Box\forall\Bigl(q\to\bigl(\Diamond_h q\lor\Diamond_v q\lor(\Diamond_v\Box_h s\land\Diamond_h\Box_v\neg s)\bigr)\Bigr).
$$

There is an interpretation of $q$ and $s$ making $\psi$ true at $(w_0,d_0)$, with the worlds, domain, and all other predicate interpretations unchanged, if and only if either an infinite $R_h^{\mathcal M}\cup R_v^{\mathcal M}$-path starts at $(w_0,d_0)$ or a nonconfluent grid point is reachable from $(w_0,d_0)$ by a finite path in that union. The finite path may have length zero.

## Depends on

- [Grid relations in the Q¹S5 tiling reduction](q1s5-tiling-grid-relations.md)

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, “Deciding the existence of interpolants and definitions in first-order modal logic”, *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), Section 4.1, p. 6:10, for universal world accessibility, and Section 5, pp. 6:25–6:26, for confluence, the formula $\psi$, and conditions (c1)–(c2).
