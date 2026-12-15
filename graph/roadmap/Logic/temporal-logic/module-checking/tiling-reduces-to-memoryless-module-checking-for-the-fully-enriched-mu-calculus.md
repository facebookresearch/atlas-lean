# Tiling reduces to memoryless module checking for the fully enriched μ-calculus

Let $T = \{t_1, \ldots, t_m\}$ be a finite set of tile types with relations $H, V \subseteq T^2$ of types that may not be horizontally, respectively vertically, adjacent, and let $\varphi_T$ be a fully enriched μ-calculus formula for $(T, H, V)$ as below. Let $\mathcal M_T = \langle W_s, W_e, W_0, R, L\rangle$ be the [module](module-checking.md) over the atomic programs $l^-$ and $v$, the atomic propositions $t_1, \ldots, t_m$ and the nominals $o_1, \ldots, o_m$ with $W_s = \emptyset$, $W_e = \{x_1, \ldots, x_m, y_1, \ldots, y_m\}$, $W_0 = \{x_1, \ldots, x_m\}$, $t_i$ true exactly at $x_i$ and $y_i$, $o_i$ true exactly at $x_i$, $R(v) = \{(x_i, x_j), (y_i, y_j) : i, j \le m\}$ and $R(l^-) = \{(x_i, y_j), (y_i, x_j) : i, j \le m\}$. Then $\mathcal M_T \models_r \neg\varphi_T$ in the memoryless module checking sense if and only if there is no tiling of the infinite grid $\mathbb N \times \mathbb N$ by $T$ that respects $H$ and $V$.

## Depends on

- [Module checking](module-checking.md)

## Proof depends on

None.

## Expansion

- Define the formulas of the fully enriched μ-calculus, with inverse programs, graded modalities and nominals, and their semantics on Kripke structures (Ferrante, Murano and Parente, Sections 2.2 and 7).
- Define grid models over the programs $l^-$ and $v$ (Ferrante, Murano and Parente, Section 7).
- Define when a grid model corresponds to a tiling of $\mathbb N \times \mathbb N$ (Ferrante, Murano and Parente, Section 7).
- Define the formula $\varphi_T$ of Bonatti and Peron for a tile set with adjacency constraints (used without definition in Ferrante, Murano and Parente, proof of Theorem 4, citing Bonatti and Peron).
- Prove that every model of $\varphi_T$ is a grid model that corresponds to a tiling of $\mathbb N \times \mathbb N$ respecting $H$ and $V$ (used without proof in Ferrante, Murano and Parente, proof of Theorem 4, citing Bonatti and Peron).
- Define the set $\mathrm{graphs}(\mathcal M)$ of Kripke structures obtained from a module by memoryless pruning of its environment choices (Ferrante, Murano and Parente, Section 7).
- Define $\mathcal M \models_r \varphi$ as $K \models \varphi$ for every $K \in \mathrm{graphs}(\mathcal M)$ (Ferrante, Murano and Parente, Section 7).
- Prove that for every tiling of $\mathbb N \times \mathbb N$ by $T$ respecting $H$ and $V$, some $K \in \mathrm{graphs}(\mathcal M_T)$ corresponding to it satisfies $\varphi_T$ (used without proof in Ferrante, Murano and Parente, proof of Theorem 4).

## Sources

- A. Ferrante, A. Murano and M. Parente, "Enriched MU-Calculi Module Checking", *Logical Methods in Computer Science* 4(3), 2008, paper 1, doi:10.2168/LMCS-4(3:1)2008; read as arXiv:0805.3462v2, <https://arxiv.org/abs/0805.3462v2>: Section 7, Theorem 4 and its proof.
