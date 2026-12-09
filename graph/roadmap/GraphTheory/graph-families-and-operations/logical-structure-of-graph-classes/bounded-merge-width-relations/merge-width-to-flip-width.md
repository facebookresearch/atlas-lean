# Bounded merge-width implies bounded flip-width

For every nonempty finite simple graph $G$ and every integer radius $r\ge 1$,

$$
\mathrm{fw}_r(G) \le 4^{\mathrm{mw}_{2r-1}(G)}.
$$

Here $\mathrm{fw}_r$ is the least width with which the flipper can isolate the runner in the radius-$r$ game. For a class of bounded merge-width, fixing $r$ gives a uniform bound at radius $2r-1$ and hence a uniform bound on radius-$r$ flip-width. No bound independent of $r$ is required.

## Proof idea

First set $R_1=\varnothing$ in the merge sequence. Since $\mathcal P_1$ consists of singletons, adjacency between any two parts is constant even with no pairs resolved. This leaves the width at every radius unchanged: it is measured using $(\mathcal P_{t-1},R_t)$ only for $t\ge 2$.

Now read the sequence backwards. Its partitions get finer and its sets of resolved pairs shrink. For each pair of parts, the unresolved pairs are either all edges or all nonedges. In the former case flip that pair of parts; in the latter leave it alone. The resulting graph has edges only among resolved pairs, so the final graph has no edges because its resolved set is $R_1=\varnothing$.

The full partition at a step can be large; it is not itself a legal bounded-width move. If the radius-$(2r-1)$ width is at most $s$, the local simulation in Lemma 7.12 replaces that flip by a $4^s$-flip. It works for **every** vertex the runner can next reach from the current position: the new radius-$r$ ball there lies inside the corresponding ball of the prescribed flip. Maintaining this inclusion round by round traps the runner when the prescribed graph becomes edgeless.

## Depends on

- [Radius-$r$ merge-width](../merge-width.md)
- [Radius-$r$ flip-width and the flipper game](../flip-width.md)

## Proof depends on

- [Merge sequences and resolved pairs](../merge-width.md)
- [Partition flips and legal runner moves](../flip-width.md)

## Expansion

State the width-preserving correspondence between merge sequences and restrained flip sequences (Definition 7.9 and Lemma 7.10). Then prove the local simulation (Lemma 7.12): the parts reached within $2r-1$ steps in the previous restraint and their flip patterns determine a partition with at most $4^s$ parts.

## Sources

- Jan Dreier and Szymon Toruńczyk, [“Merge-width and First-Order Model Checking,” STOC 2025](https://doi.org/10.1145/3717823.3718259), pp. 1944–1955. [Full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Theorem 1.7 and Section 7.3, Theorem 7.6 and Lemmas 7.8, 7.10–7.12 (pp. 38–41).
