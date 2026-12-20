# Shattering a vertex set by a formula

A *coloured graph* $G^+$ is a simple undirected graph together with a fixed set of unary colour predicates that partition its vertex set, so that each vertex has exactly one colour. Let $\varphi(x, y)$ be a first-order formula with two free variables $x$ and $y$ over the signature of coloured graphs (the adjacency relation $E$, equality and the colour predicates). Let $G^+$ be a coloured graph and $W$ a set of its vertices. The formula $\varphi$ *shatters* $W$ in $G^+$ if there are vertices $a_R$ of $G^+$, one for each subset $R\subseteq W$, such that for every $R\subseteq W$ and every $b\in W$,

$$
G^+\models\varphi(a_R, b)\iff b\in R.
$$

The vertices $a_R$ may lie in $W$.

Let $G$ be an uncoloured graph and $W\subseteq V(G)$. The formula $\varphi$ *monadically shatters* $W$ in $G$ if $\varphi$ shatters $W$ in some colouring $G^+$ of $G$.

For $W=\emptyset$ the condition asks only for one vertex $a_\emptyset$, so the empty set is shattered exactly when the graph has at least one vertex.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, Section 4, definitions before Fact 4.2 (p. 1557); [full version](https://arxiv.org/abs/2403.15201v2), Section 4, paragraph “Graphs” (p. 15, coloured graphs), and Section 8.2, definitions before Fact 8.9 (p. 31). Both versions let $b$ range over a set $P$ that they do not define; the statement above takes $b\in W$, as both proofs of the shattering bound do (STOC 2024, proof of Lemma 4.3, p. 1558; full version, proof of Lemma 8.10, p. 32).
