# Attractor decompositions and $n$-Strahler number

Let $G = (V, E, L)$ be a countable edge-labeled $I$-parity graph without dead ends under the max-parity convention of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md) and [parity transduction games](parity-transduction-games.md). The parity graph $G$ is *even* if every infinite path in $G$ is max-parity accepting. For $E' \subseteq E$, the *attractor* of $E'$ in $G$ is $\mathrm{Attr}(E', G) = \{v \in V \mid \text{every infinite path from } v \text{ in } G \text{ traverses an edge in } E'\}$, and for $V' \subseteq V$, $\mathrm{Attr}(V', G)$ is the set of vertices from which every infinite path eventually visits $V'$ (the one-player analogue of an [attractor in a parity game](../../parity-games/attractor.md)). Write $G|_{V'}$ for the subgraph induced on $V' \subseteq V$ and $G \setminus E'$ for $(V, E \setminus E', L|_{E \setminus E'})$.

Given an even natural number $h$ with $\max(I) \le h$ and an ordinal $\kappa$, an *$(h\text{-level}, \kappa\text{-width})$-attractor decomposition* of $G$ is defined recursively as a tuple $D = (H, A_0, \{(S_i, A_i, D_i)\}_{0 < i < \ell})$ where:

- $\ell \le \kappa$;
- $H \subseteq E$ is the set of edges of priority $h$ in $G$, and $A_0 = \mathrm{Attr}(H, G)$;
- for each ordinal $i$ with $0 < i < \ell$, setting $V_i = V \setminus \bigcup_{j < i} A_j$ and $G_i = (G \setminus H)|_{V_i}$:
  - $S_i \subseteq V_i$ is nonempty, $(G \setminus H)|_{S_i}$ uses only priorities at most $h - 2$, has no terminal vertices, and is closed under successors in $G_i$;
  - $A_i = \mathrm{Attr}(S_i, G_i)$;
  - $D_i$ is an $((h - 2)\text{-level}, \kappa\text{-width})$-attractor decomposition of $(G \setminus H)|_{S_i}$;
- $V = \bigcup_{i < \ell} A_i$.

In the base cases ($h = 0$ or $\kappa = 0$), an attractor decomposition is simply $(H, V)$ (every vertex lies in the attractor of $H$).

An *ordered tree of finite depth* (with countable well-ordered branching) is defined inductively as either the *leaf tree* $\langle \rangle$ of depth $1$, or $T = \langle (T_k)_{k \in K} \rangle$ where $K$ is a countable well-ordered set and each $T_k$ is an ordered tree of finite depth with $\sup_{k \in K} \mathrm{depth}(T_k) < \infty$ (with $\mathrm{depth}(T) = 1 + \max_{k \in K} \mathrm{depth}(T_k)$ when $K \ne \emptyset$). The *tree-shape* of an attractor decomposition $D = (H, A_0, \{(S_i, A_i, D_i)\}_{0 < i < \ell})$ is $\langle \rangle$ when the family of sub-decompositions is empty (including the base cases $(H, V)$ and $\ell \le 1$), and otherwise $\langle (T_i)_{0 < i < \ell} \rangle$ where $T_i$ is the tree-shape of $D_i$. An accepting run of a parity tree automaton (viewed as an even parity graph) has *tree-shape* $T$ if it admits an attractor decomposition of tree-shape $T$.

For each $n \in \mathbb{N}$, the *$n$-Strahler number* $\mathcal{S}_n(T) \in \mathbb{N}_+$ of an ordered tree $T$ of finite depth is defined by recursion:

- $\mathcal{S}_n(\langle \rangle) = 1$;
- for $T = \langle (T_k)_{k \in K} \rangle$ with nonempty $K$, let $m = \max\{\mathcal{S}_n(T_k) \mid k \in K\}$; if at least $n + 1$ indices $k \in K$ satisfy $\mathcal{S}_n(T_k) = m$, then $\mathcal{S}_n(T) = m + 1$, and otherwise $\mathcal{S}_n(T) = m$.

For an edge-labeled [parity game](parity-transduction-games.md) $\mathcal{G} = (V_E \sqcup V_A, E, L)$ with starting vertex $v_0 \in V$, a strategy $\sigma$ for Eve induces the *strategy parity graph* $\mathcal{G}_\sigma$, obtained from the unfolding of $\mathcal{G}$ rooted at $v_0$ by removing every outgoing edge from an Eve position other than the edge selected by $\sigma$ and restricting to the histories reachable from the root $v_0$ (so every infinite path in $\mathcal{G}_\sigma$ is a suffix of a play from $v_0$ consistent with $\sigma$, and $\mathcal{G}_\sigma$ is even if and only if $\sigma$ wins from $v_0$). The game $\mathcal{G}$ (from $v_0$) has *$n$-Strahler number* $j$ if Eve has a winning strategy $\sigma$ in $\mathcal{G}$ from $v_0$ whose induced even parity graph $\mathcal{G}_\sigma$ admits an attractor decomposition whose tree-shape has $n$-Strahler number $j$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)
- [Parity transduction games](parity-transduction-games.md)
- [Parity game](../../parity-games/parity-game.md)
- [Attractor](../../parity-games/attractor.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For every $n \in \mathbb{N}$, $\mathcal{S}_n(T)$ is at most the depth of $T$ (Idir and Lehtinen, ICALP 2025, Section 4.1, p. 160:12), and coincides with the largest $k$ such that $T$ admits a complete $(n + 1)$-ary tree of depth $k$ as a minor under subtree deletion and single-child contraction, with $n = 1$ recovering the classical Strahler number (Section 1, p. 160:3).

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Section 1, p. 160:3 (minor characterization of $n$-Strahler number via complete $(n + 1)$-ary trees), Section 2.1, p. 160:5 (attractor in parity graphs), Section 2.2, pp. 160:5–160:6 ($(h\text{-level}, \kappa\text{-width})$-attractor decompositions), Section 2.5, p. 160:8 (countable well-ordered trees of finite depth with leaf depth $1$, differing from the finite-branching uniform-height leaf-height-$0$ convention of [ordered rooted trees](../../parity-game-algorithms/ordered-and-universal-trees/tree.md), and tree-shapes of attractor decompositions and runs), and Section 4.1, p. 160:12 (recursive definition of $\mathcal{S}_n(T)$ and $n$-Strahler number of a parity game).
