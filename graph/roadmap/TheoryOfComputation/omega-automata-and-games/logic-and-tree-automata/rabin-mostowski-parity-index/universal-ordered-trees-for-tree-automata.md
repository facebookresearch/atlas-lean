# Universal ordered trees for parity tree automata

Consider countable well-ordered trees of finite depth as defined in [attractor decompositions and $n$-Strahler number](attractor-decompositions-and-n-strahler-number.md) (extending the finite-branching uniform-height [universal trees](../../parity-game-algorithms/ordered-and-universal-trees/universal-trees.md) used for finite parity games).

An ordered tree $T = \langle (T_i)_{i \in I} \rangle$ is *isomorphically embedded* in an ordered tree $T' = \langle (T'_j)_{j \in J} \rangle$ if either $I$ is empty, or there exists a strictly increasing map $\phi : I \to J$ such that for every $i \in I$, $T_i$ is isomorphically embedded in $T'_{\phi(i)}$. Given a set $\mathcal{T}$ of ordered trees, an ordered tree $U$ is *universal for $\mathcal{T}$* if every $T \in \mathcal{T}$ is isomorphically embedded in $U$.

Given a complete edge-labeled nondeterministic parity tree automaton $\mathcal{A}$ over a finite nonempty alphabet $\Sigma$ with edge-labeled acceptance game $\mathcal{G}(\mathcal{A}, t)$ (as defined in [parity transduction games](parity-transduction-games.md), extending [acceptance of a tree as a game](../../automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md)), an ordered tree $U$ is *universal for $\mathcal{A}$* if $U$ is universal for some set $\mathcal{T}$ of ordered trees such that for every [regular infinite tree](../../automata-on-infinite-trees/regular-infinite-trees.md) $t \in L(\mathcal{A})$, Eve has a winning strategy in $\mathcal{G}(\mathcal{A}, t)$ from $(\varepsilon, q_I)$ whose induced even parity graph admits an attractor decomposition with tree-shape in $\mathcal{T}$.

For positive integers $n, k, d \in \mathbb{N}_+$, the *canonical universal tree* $\mathcal{U}_{n, k, d}$ is defined recursively as follows, where $\omega(T)$ denotes the $\omega$-fold well-ordered repetition of $T$:

- $\mathcal{U}_{n, 1, 1} := \langle \rangle$;
- when $d < k$, $\mathcal{U}_{n, k, d}$ is undefined;
- when $d \ge k$ and $(d, k) \ne (1, 1)$, writing $U := \mathcal{U}_{n, k - 1, d - 1}$,

$$
\mathcal{U}_{n, k, d} := \langle \omega(U), \mathcal{U}_{n, k, d - 1}, \omega(U), \dots, \mathcal{U}_{n, k, d - 1}, \omega(U) \rangle
$$

with $n$ occurrences of $\mathcal{U}_{n, k, d - 1}$ (omitted when $d - 1 < k$, i.e., when $\mathcal{U}_{n, k, d - 1}$ is undefined) and omitting the $\omega(U)$ blocks when $k = 1$ (where $\mathcal{U}_{n, 0, d - 1}$ is undefined).

## Depends on

- [Parity transduction games](parity-transduction-games.md)
- [Attractor decompositions and $n$-Strahler number](attractor-decompositions-and-n-strahler-number.md)
- [Regular infinite trees](../../automata-on-infinite-trees/regular-infinite-trees.md)
- [Acceptance of a tree as a game](../../automata-on-infinite-trees/acceptance-of-a-tree-as-a-game.md)
- [Universal trees](../../parity-game-algorithms/ordered-and-universal-trees/universal-trees.md)

## Proof depends on

None.

## Sources

- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Section 2.5, p. 160:8 (isomorphic embedding and universal trees for sets of countable well-ordered trees of finite depth), and Section 5, pp. 160:14–160:15 (universal ordered tree for a parity tree automaton $\mathcal{A}$, and recursive construction of $\mathcal{U}_{n, k, d}$ with Figure 2).
