# Every initial solution reaches a final vertex

In the extended-equation graph $\mathcal G_F$, fix an initial vertex $V_0$ with word $W_{\mathrm{init}}$ and a solution $(\mathrm{id},\sigma)$ at that vertex. There is a path

$$
V_0\xrightarrow{h_1}V_1\to\cdots\xrightarrow{h_t}V_t
$$

to a final vertex $V_t$ with word $W'$ such that

$$
\sigma(W_{\mathrm{init}})=(h_1\circ\cdots\circ h_t)(W').
$$

The path is chosen for the given solution, not just for some solution to the same equation.

## Depends on

- [The initial equation with protected variables](initial-equation-with-protected-variables.md)
- [The extended-equation graph and its finite control](extended-equation-graph-and-finite-control.md)

## Proof depends on

- [Transporting solutions across an equation-graph arc](solution-transport-across-an-arc.md)
- [Compression rounds for general monoid solutions](general-monoid-compression-rounds.md)
- [Termination of alternating block and pair compression](termination-of-alternating-compression.md)

## Expansion

The stored-length bound controls space. The separate termination argument uses the sum of the decoded variable-image lengths: popping a constant strictly decreases this sum, and the other steps do not increase it.

## Sources

- L. Ciobanu, V. Diekert and M. Elder, [*Solution Sets for Equations over Free Groups are EDT0L Languages*](https://doi.org/10.1007/978-3-662-47666-6_11), ICALP 2015; [full conference version](https://arxiv.org/abs/1502.03426v3), §2.9, Lemma 8 and its proof (termination); §4, “General compression,” opening path statement, reuse of the standard block stage and conclusion of the proof of Theorem 2.
