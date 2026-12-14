# Bojańczyk–Pilipczuk definability equals recognizability for bounded tree-width

For every bound on tree-width, a class of finite graphs of that tree-width is definable in counting monadic second-order logic exactly when it is recognizable, i.e. has finitely many Myhill–Nerode classes for gluing along boundaries.

**Theorem (Bojańczyk and Pilipczuk, 2016).** Fix $k \in \mathbb N$. A class $\mathcal L$ of finite graphs is recognizable if for every $\ell$ the equivalence on $\ell$-boundaried graphs, relating $G$ and $H$ when $G \oplus F \in \mathcal L \iff H \oplus F \in \mathcal L$ for every $\ell$-boundaried graph $F$ (with $\oplus$ gluing along the boundary), has finitely many classes. For every class $\mathcal L$ of graphs of tree-width at most $k$, $\mathcal L$ is recognizable if and only if $\mathcal L$ is definable by a sentence of counting monadic second-order logic $\mathrm{CMSO}_2$ (with quantification over vertex and edge sets and predicates for set cardinality modulo constants).

## Expansion

Definability implies recognizability by Courcelle's recognizability theorem: for every class of finite graphs definable in $\mathrm{CMSO}_2$ and every $\ell$, the equivalence on $\ell$-boundaried graphs has finitely many classes. For the converse, Bojańczyk and Pilipczuk show that for every $k$ there is an $\mathrm{MSO}_2$ transduction that, given a graph of tree-width at most $k$, outputs some tree decomposition of width bounded by a function of $k$; recognizability then makes membership a regular property of the decomposition, and pulling the tree automaton back through the transduction gives a $\mathrm{CMSO}_2$ definition, which is Courcelle's conjecture.

Key unstated prerequisites needed before this node is ready for formalization:

- Courcelle's recognizability theorem for $\mathrm{CMSO}_2$ (the page on linear-time model checking linked below states a consequence of the same translation of formulas into tree automata, not the finiteness of the equivalence)
- MSO transductions and the definability of tree decompositions of bounded width
- Myhill–Nerode equivalence for boundaried graphs and its relation to tree automata on decompositions

## Depends on

- [Tree-width at most $k$](../../../../GraphTheory/planar-graphs-and-minors/tree-width/has-treewidth-at-most.md)

## Proof depends on

- [Courcelle's theorem: linear-time $\mathrm{MSO}_2$ model checking on bounded treewidth](../../../fine-grained-complexity/parameterized-treewidth-and-kernelization/courcelle-theorem-mso2-linear-time.md)

## Sources

- M. Bojańczyk and M. Pilipczuk, "Definability equals recognizability for graphs of bounded treewidth", in *Proceedings of the 31st Annual ACM/IEEE Symposium on Logic in Computer Science* (2016), 407–416, [doi:10.1145/2933575.2934508](https://doi.org/10.1145/2933575.2934508) (main theorem).
