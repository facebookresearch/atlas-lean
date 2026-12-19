# Closed families form a legitimate lattice

Let $X$ be a finite set, $r \ge 2$, and $\mathcal P \subseteq 2^X$ an ambient family containing the empty set and every singleton $\{x\}$, $x \in X$. Then the [lattice $\mathfrak M$ of $r$-closed subfamilies of $\mathcal P$](r-closed-families-and-their-lattice.md), with

$$\ulcorner \mathcal A \urcorner \sqcap \ulcorner \mathcal B \urcorner = \ulcorner \mathcal A \cap \mathcal B \urcorner, \qquad \ulcorner \mathcal A \urcorner \sqcup \ulcorner \mathcal B \urcorner = \ulcorner (\mathcal A \cup \mathcal B)^\star \urcorner,$$

is a [legitimate lattice](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md). The operations are well defined because $\ulcorner \mathcal A_1 \urcorner \subseteq \ulcorner \mathcal A_2 \urcorner$ implies $\mathcal A_1 \subseteq \mathcal A_2$ for closed $\mathcal A_1, \mathcal A_2$; and $A(x) = \ulcorner \{x\} \urcorner$, $A(1) = \ulcorner \mathcal P \urcorner$, $A(0) = \ulcorner \emptyset \urcorner$ lie in $\mathfrak M$.

## Depends on

- [Legitimate lattices and the distance of a monotone function](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md)
- [$r$-closed families of an ambient family and their lattice](r-closed-families-and-their-lattice.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.10.1, Lemma 9.31 and its proof, p. 276. The hypothesis that $\mathcal P$ contains $\emptyset$ and every singleton is not in the lemma's statement; its proof uses it, since $A(1) = \ulcorner \mathcal P \urcorner = 2^X$ needs $\emptyset \in \mathcal P$ and $A(x) = \ulcorner \{x\} \urcorner \in \mathfrak M$ needs $\{x\} \in \mathcal P$. $\mathrm{Per}_s$ satisfies it.
