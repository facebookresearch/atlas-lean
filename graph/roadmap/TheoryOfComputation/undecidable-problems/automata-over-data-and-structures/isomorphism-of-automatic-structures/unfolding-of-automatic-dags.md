# Unfoldings of automatic dags of bounded height are automatic

Unfolding a directed acyclic graph of bounded height into the forest of its paths that start at roots keeps it automatic, and an automatic presentation of the unfolding can be computed.

**Theorem.** Let $D = (V, E)$ be a directed acyclic graph (a dag). Its *height* is the largest number of edges of a directed path in $D$, and a *root* of $D$ is a node with no incoming edge. The *unfolding* $\mathrm{unfold}(D)$ is the forest whose nodes are the directed paths $(v_1, \dots, v_m)$ of $D$, with $m \ge 1$, that start at a root $v_1$, with an edge from each such path to every path that extends it by one more node; its roots are the one-node paths $(v)$, $v$ a root of $D$. There is an algorithm that, given $k \in \mathbb N$ and an [automatic presentation](automatic-structure.md) of a dag $D$ of height at most $k$, computes an automatic presentation of $\mathrm{unfold}(D)$ in which each path $(v_1, \dots, v_m)$ is the convolution $v_1 \otimes \cdots \otimes v_m$ of its nodes; in particular each root $v$ of $D$ itself represents the one-node path $(v)$.

## Depends on

- [Automatic structure](automatic-structure.md)

## Proof depends on

- [Finding the vertices without predecessors in an automatic graph](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/regular-and-automatic-relations/vertices-without-predecessors.md)
- [Relations definable with infinity and modular quantifiers in automatic structures are computably FA recognizable](definable-relations-in-automatic-structures.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 4.2, p. 11 (dags, their height and roots, the unfoldings $\mathrm{unfold}(D)$, and Lemma 15 with its proof, whose universe is the set of convolutions of the paths from roots).
