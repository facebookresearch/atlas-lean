# The Δ₂ formula of a deterministic tiling puzzle

Let $G = \langle T, R, E, \mathit{ok}\rangle$ be a [deterministic tiling puzzle](deterministic-tiling-puzzle.md). Its formulas use object variables as the only terms, implication and universal quantification (the language of the [Mints hierarchy](mints-hierarchy-of-implicational-universal.md)), and the signature:

- nullary relation symbols $\mathit{start}$ and $\mathit{loop}$;
- a unary relation symbol $\mathit{add}$;
- a unary relation symbol for each tile of $T$, written like the tile, so that $E(x)$ and $\mathit{ok}(x)$ are atoms;
- unary relation symbols $A$ and $B$, for positions in the bottom row and in the leftmost column;
- binary relation symbols $H$ and $V$, for horizontal and vertical neighbours: $H(x, y)$ stands for the position $y$ sitting immediately to the right of the position $x$, and $V(x, y)$ for $y$ sitting immediately above $x$.

These relation symbols are pairwise distinct; in particular, distinct tiles have distinct symbols, all different from $A$, $B$ and $\mathit{add}$.

The environment $\Gamma_G$ is the finite set of the following formulas, where implication associates to the right.

- **(0)** For every $K, L, M, N \in T$, with $T_0 = R(K, L, M, N)$:

    $$
    \forall x\, \forall y\, \forall z\, \forall u\, \forall v\, \bigl(K(y) \to L(z) \to M(u) \to N(v) \to V(z, y) \to H(z, u) \to H(u, v) \to (T_0(x) \to H(y, x) \to V(u, x) \to \mathit{loop}) \to \mathit{add}(x)\bigr).
    $$

- **(1)** The formula

    $$
    \bigl(\forall x\, (E(x) \to A(x) \to B(x) \to \mathit{loop})\bigr) \to \mathit{start}.
    $$

- **(2)** The formula

    $$
    \forall x\, \forall y\, \bigl(E(y) \to A(y) \to (H(y, x) \to E(x) \to A(x) \to \mathit{loop}) \to \mathit{add}(x)\bigr).
    $$

- **(3)** The formula

    $$
    \forall x\, \forall y\, \bigl(E(y) \to B(y) \to (V(y, x) \to E(x) \to B(x) \to \mathit{loop}) \to \mathit{add}(x)\bigr).
    $$

- **(4)** The formula $\forall x\, (\mathit{ok}(x) \to \mathit{loop})$.
- **(5)** The formula $(\forall x\, \mathit{add}(x)) \to \mathit{loop}$.

For each listing $\zeta_1, \dots, \zeta_k$ of the formulas of $\Gamma_G$, in any order, the formula of $G$ is

$$
\Phi_G = \zeta_1 \to \zeta_2 \to \dots \to \zeta_k \to \mathit{start}.
$$

The pages that use $\Phi_G$ hold for every such listing, except where a page fixes its own listing.

## Depends on

- [Deterministic tiling puzzles](deterministic-tiling-puzzle.md)
- [Mints hierarchy of implicational-universal formulas](mints-hierarchy-of-implicational-universal.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 4, the signature, the formulas (0)–(5) of $\Gamma_G$ and the formula $\Phi_G$ (pp. 9–11 of arXiv:1610.02675v3).
