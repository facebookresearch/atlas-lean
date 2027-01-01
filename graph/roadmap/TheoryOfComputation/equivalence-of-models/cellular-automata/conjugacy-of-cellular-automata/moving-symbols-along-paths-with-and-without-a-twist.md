# Moving symbols along the paths of a path rule, with and without a twist

Let $\delta$ be an acyclic [path rule](path-rules-on-the-square-grid.md) over the alphabet $A$, with the partial maps $S_c$. For $c\in A^{\mathbb Z^2}$ let $g_c$ be the permutation of $\mathbb Z^2\times\{+,-\}$ that goes along every path on the side $+$, turns at the last cell, and comes back on the side $-$:

$$
g_c(p,+)=\begin{cases}(S_c(p),+)&\text{if }S_c(p)\text{ is defined},\\(p,-)&\text{otherwise,}\end{cases}\qquad
g_c(p,-)=\begin{cases}(S_c^{-1}(p),-)&\text{if }p\text{ has a predecessor},\\(p,+)&\text{otherwise.}\end{cases}
$$

Let $\tau_c$ exchange $(p,+)$ and $(p,-)$ for every cell $p$ without a predecessor and fix all other elements, and put $f_c=\tau_c\circ g_c^2$. So $f_c$ is twice as fast, and it is twisted at the first cell of each path. Let $F$ and $G$ be the reversible two-dimensional [automata that move symbols](entropy-of-automata-that-permute-symbols-along-a-fixed-layer.md) of $\{0,1\}$ by $f_c$ and by $g_c$:

$$
F(c,w)=(c,\,w\circ f_c^{-1}),\qquad G(c,w)=(c,\,w\circ g_c^{-1}),\qquad w\in\{0,1\}^{\mathbb Z^2\times\{+,-\}} .
$$

Local rules of $F$ and $G$ can be computed from $\delta$, and the following holds.

1. If no configuration has an infinite path, then $F$ and $G$ are strongly [conjugate](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) and have entropy $0$.
2. If some configuration has an infinite path, and if no configuration has more than $r$ infinite paths, then $1\le h(G)\le2r$ and $h(F)=2h(G)$. In particular $h(F)>h(G)$.

## Depends on

- [Path rules on the square grid](path-rules-on-the-square-grid.md)
- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)
- [Entropy of automata that permute symbols along a fixed layer](entropy-of-automata-that-permute-symbols-along-a-fixed-layer.md), for the automaton of a family of permutations

## Proof depends on

- [Entropy of automata that permute symbols along a fixed layer](entropy-of-automata-that-permute-symbols-along-a-fixed-layer.md)
- [Path rules on the square grid](path-rules-on-the-square-grid.md), item 3, for the bound on the length of the paths

## Expansion

On a path with $k$ cells both $f_c$ and $g_c$ are one cycle of length $2k$; on an infinite path $f_c$ has twice as many infinite orbits as $g_c$. A source check compares the two automata with those that the article cited below closes into a ring and into a Möbius strip.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531); in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), Section 5.1, pp. 14–17: background, for two automata that move symbols along valid paths, closed into a ring and into a Möbius strip.

The construction in this form and the proofs are derived here.
