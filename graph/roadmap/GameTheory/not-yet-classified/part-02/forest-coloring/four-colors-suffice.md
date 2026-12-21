# Four-color winning strategy on every finite forest

Let $G$ be any finite acyclic simple graph, possibly disconnected or empty, with decidable
vertex equality. Initially all vertices are blank and there are four colors. Alice starts;
both players must color one blank vertex at a time, never matching a colored neighbor.
Bob wins immediately if some blank vertex has no legal color. Against all of Bob's legal
choices Alice can force a full proper coloring within $|V|$ moves, counting both players.

## Sources

- Dunn, Larsen, Lindke, Retter and Toci, [arXiv:1410.5223v1](https://arxiv.org/abs/1410.5223v1), 20 October 2014, §2, Theorem 4, p. 3 (Faigle et al.). The alternating-play guarantee with an auxiliary active set in each rooted component is proved here.
