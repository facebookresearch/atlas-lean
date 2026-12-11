# Tightness is equivalent to acyclicity of positive dependencies

Let $P$ be a finite ground normal program over a finite atom set $A$. Draw an edge from the head of each rule to each atom in its positive body. No edge is contributed by a negative body occurrence. Then $P$ admits a level map into the natural numbers strictly decreasing along these edges if and only if this directed graph has no directed cycle.

## Depends on

- [Tight normal programs](tight-normal-program.md)
- [Absence of a directed cycle](../../../ComputerScience/graph-algorithms/traversal-and-connectivity/topological-sorting/is-acyclic.md)

## Proof depends on

- A strictly descending sequence of natural numbers cannot return to its starting value. In a finite acyclic graph, give each vertex the maximum length of a path starting there; every edge strictly decreases this value.

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.2, p. 26, the definition before Proposition 3.5: tight programs by a level mapping, and the remark that programs without positive bodies are trivially tight. A level mapping there takes values in the ordinals (Section 2.5, p. 15). For a finite program, natural numbers suffice.
- E. Erdem and V. Lifschitz, "Tight logic programs", arXiv:cs/0302038, 2003, <https://arxiv.org/abs/cs/0302038>, Section 5, p. 7: a program with finitely many atoms is *absolutely tight* iff its positive dependency graph has no cycle. For programs of normal rules this is the propositional case of Fages's original condition (p. 8).
