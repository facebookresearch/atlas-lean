# $r$-closed families of an ambient family and their lattice

Let $X$ be a finite set and $r \ge 2$ an integer. Sets $F_1, \dots, F_r$ *imply* a set $F_0$, written $F_1, \dots, F_r \vdash F_0$, if $F_i \cap F_j \subseteq F_0$ for all $1 \le i < j \le r$. A family $\mathcal F$ implies $F$, written $\mathcal F \vdash F$, if there are not necessarily distinct members $F_1, \dots, F_r$ of $\mathcal F$ with $F_1, \dots, F_r \vdash F$.

Fix an *ambient* family $\mathcal P \subseteq 2^X$. A family $\mathcal F \subseteq \mathcal P$ is *$r$-closed* (or *closed*) if $\mathcal F \vdash F$ and $F \in \mathcal P$ imply $F \in \mathcal F$. An intersection of closed families is closed, so every $\mathcal A \subseteq \mathcal P$ is contained in a smallest closed family $\mathcal A^\star$, its *closure*. The *lattice of $\mathcal P$* is

$$\mathfrak M = \{\ulcorner \mathcal A \urcorner : \mathcal A \subseteq \mathcal P \text{ is } r\text{-closed}\},$$

where $\ulcorner \mathcal A \urcorner$ is the [monotone family generated](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md) by $\mathcal A$, with the operations $\ulcorner \mathcal A \urcorner \sqcap \ulcorner \mathcal B \urcorner = \ulcorner \mathcal A \cap \mathcal B \urcorner$ and $\ulcorner \mathcal A \urcorner \sqcup \ulcorner \mathcal B \urcorner = \ulcorner (\mathcal A \cup \mathcal B)^\star \urcorner$ for closed $\mathcal A, \mathcal B$. For a family $\mathcal F$, $\min(\mathcal F)$ is the antichain of its inclusion-minimal members.

## Depends on

- [Legitimate lattices and the distance of a monotone function](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.10.1, pp. 275–276, with the lattice operations of Lemma 9.31 and the definition of $\min(\mathcal F)$ before Lemma 9.32.
