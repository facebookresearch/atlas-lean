# Short Yao–Yao paths for six-cone Theta edges: proof steps

Bauer and Damian’s Theorem 7 gives, for every arc $a\to b$ of the [six-cone Theta graph](../six-cone-theta-graph.md), a path of length at most $5.832\,|ab|$ in $YY_{6m}$ for $m\ge6$. Its proof goes by induction on the length of the arc. In the inductive step the arc $a\to b'$ chosen by $a$ in the Yao graph, and the arc $a'\to b'$ kept at $b'$ by the second pass, are replaced by Theta paths, which the inductive hypothesis then turns into paths of $YY_{6m}$. The lemmas below bound those Theta paths, and the lengths of their edges, by cases on the cone of $a$ that contains $a'$.

- [Short Yao–Yao paths for six-cone Theta edges](short-yao-yao-paths-for-six-cone-theta-edges.md)
- [A short Theta path through the trapezoid of an empty triangle](theta-path-in-the-trapezoid-of-an-empty-triangle.md)
- [A Theta detour from a Yao neighbour to the Theta neighbour](theta-detour-from-a-yao-neighbour.md)
- [A short Theta path for an incoming Yao–Yao edge from the third or fifth cone](theta-path-for-an-incoming-edge-from-a-far-cone.md)
- [A short Theta path for an incoming Yao–Yao edge from the second cone](theta-path-for-an-incoming-edge-from-the-second-cone.md)
- [A short Theta path for an incoming Yao–Yao edge from the sixth cone](theta-path-for-an-incoming-edge-from-the-sixth-cone.md)

The proofs also use [the six-cone Theta graph](../six-cone-theta-graph.md), [directed Yao graphs](../directed-yao-graph.md) and [incoming-edge pruning](../incoming-pruning-in-a-yao-yao-graph.md); a related bound, [the 2-spanner property for non-degenerate point sets](../six-cone-theta-stretch-factor.md), is not used (see Theorem 7's status).

## Sources

- M. Bauer and M. Damian, *An Infinite Class of Sparse-Yao Spanners*, SODA 2013, pp. 184–196 ([author version, arXiv:1206.3628v1](https://arxiv.org/abs/1206.3628v1), the version read), §2, Theorem 1 and Lemmas 2–6, §3, Theorem 7, and §4, the proofs of the lemmas.
