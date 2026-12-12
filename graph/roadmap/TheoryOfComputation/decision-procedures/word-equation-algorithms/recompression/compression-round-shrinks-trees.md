# A round of compression shrinks a tree by a quarter

For every ground tree with at least two nodes, one round of chain, pair and leaf compression, with a suitable partition of the unary letters, gives a tree with fewer than three quarters of its nodes.

Let $t$ be a ground tree with at least two nodes, and let $|t|$ denote its number of nodes, its [size](term-size.md). Then there is a partition $\Gamma_1, \Gamma_2$ of the unary letters occurring in $\mathrm{ChainComp}(\Gamma, t)$, where $\Gamma$ is the set of unary letters of $t$, such that the result of the [round of compression](tree-compression.md) satisfies

$$
|\mathrm{TreeComp}(t; \Gamma_1, \Gamma_2)| < \tfrac{3}{4}\, |t| .
$$

The tree with a single node is excluded: its node is a leaf without a parent, and the round leaves it unchanged.

## Remarks

The source's claims beyond the statement above. Jeż (arXiv:1310.4367v2, Lemma 3): "If the maximal degree of nodes in t is k then in t′ = TreeComp(t) the maximal degree of a node is also at most k."

## Depends on

- [Compression of a tree](tree-compression.md)
- [Size of a ground term](term-size.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Theorem 1 with Lemmas 1 and 2 (Section 2.2, the proof counts leaves, nodes with one child and the other nodes, and uses a random partition for Claim 1), and Lemma 3; the source states Theorem 1 for every tree, and the page requires at least two nodes
