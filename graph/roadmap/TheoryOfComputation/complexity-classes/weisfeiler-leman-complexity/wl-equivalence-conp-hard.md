# Deciding Weisfeiler–Leman equivalence with the dimension in the input is coNP-hard

Consider the decision problem that answers true on a bit word exactly when the word is a
[code](wl-pair-encoding.md) $\langle G, H, k\rangle$ of [finite simple graphs](graph.md) $G$ and $H$
and a natural number $k \ge 1$ such that $G$ and $H$ are
[$k$-dimensional Weisfeiler–Leman equivalent](equivalent.md). This decision problem is coNP-hard:
every decision problem in [coNP](../the-classes-p-np-and-conp/co-np.md) has a
[polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
to it, a function on bit words, computable in polynomial time in the canonical sense of those pages,
that maps each word to a word on which the two problems give the same answer.

For $k = 1$ the equivalence is that of color refinement: starting from one color for all vertices,
a vertex's new color is its old color together with the multiset of the old colors of its
neighbors, and $G$ and $H$ have the same multiset of vertex colors at every round. For $k \ge 2$ it
is the equality, at every round, of the multisets of colors of all ordered $k$-tuples of vertices
under $k$-dimensional refinement: a tuple starts with the tables of equalities and adjacencies
among its entries, and its new color is its old color together with the multiset, over all vertices
$z$, of the vector of old colors of the tuples obtained by replacing each entry in turn by $z$. The
graphs are uncolored and may have different orders. Every other bit word gets the answer false,
including every word that is no code $\langle G, H, k\rangle$ and every code with $k = 0$. The sources
fix no encoding of the input; this page uses the codes above, with $k$ in binary, as the
[question of EXPTIME-completeness](variable-dimension-wl-equivalence-exptime-completeness.md) does.

This is the case of uncolored simple graphs of Theorem 19 of Lichter, Raßmann and Schweitzer
(Section 5, p. 13:13), who state it for $k \ge 1$ and write that "Hardness of the $k$-WL-equivalence
problem was independently observed by Seppelt". Seppelt proves as his Theorem 5 that "The problem
of deciding given graphs $G$ and $H$ and an integer $k \in \mathbb{N}$ whether $G$ and $H$ are
$k$-WL indistinguishable is coNP-hard under polynomial-time many-one reductions" (Section 1,
p. 82:3; proof in Section 8, pp. 82:14–82:15).

## Remarks

The source's claims beyond the statement above. Lichter, Raßmann and Schweitzer state their
Theorem 19 as "The problem of deciding, for a given pair of graphs $G$ and $H$ and a natural number
$k\geq 1$, whether $G\equiv_{k\text{-}\mathrm{WL}}H$ is co-NP-hard, both over uncolored simple
graphs, and over simple graphs with $4$-bounded abelian color classes" (Section 5, p. 13:13).

## Depends on

- [Binary codes of graph pairs and dimensions](wl-pair-encoding.md)
- [Weisfeiler–Leman equivalence](equivalent.md)
- [Finite simple graphs on `Fin n`](graph.md)
- [The class coNP](../the-classes-p-np-and-conp/co-np.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [TREEWIDTH ON CUBIC GRAPHS is NP-complete](../../np-completeness/graph-coloring-and-partitioning/treewidth/treewidth-cubic-np-complete.md)
- The two Cai–Fürer–Immerman graphs of a graph $G$, which are computable in polynomial time when $G$ is cubic and which $k$-dimensional Weisfeiler–Leman refinement distinguishes exactly when $G$ has treewidth at most $k$ (Lichter, Raßmann and Schweitzer, Section 5, p. 13:13).

## Sources

- M. Lichter, S. Raßmann and P. Schweitzer, "Computational Complexity of the Weisfeiler-Leman Dimension", 33rd EACSL Annual Conference on Computer Science Logic (CSL 2025), LIPIcs 326 (2025), 13:1–13:22, Section 5 (Theorem 19), p. 13:13, <https://doi.org/10.4230/LIPIcs.CSL.2025.13>.
- T. Seppelt, "An Algorithmic Meta Theorem for Homomorphism Indistinguishability", 49th International Symposium on Mathematical Foundations of Computer Science (MFCS 2024), LIPIcs 306 (2024), 82:1–82:19, Section 1 (Theorem 5), p. 82:3, and Section 8, pp. 82:14–82:15, <https://doi.org/10.4230/LIPIcs.MFCS.2024.82>.
