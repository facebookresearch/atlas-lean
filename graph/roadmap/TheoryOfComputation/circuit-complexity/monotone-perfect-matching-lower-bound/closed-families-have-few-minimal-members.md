# Closed families of small sets have few minimal members

Let $X$ be a finite set, $r \ge 2$ and $s \ge 1$ integers, and $\mathcal P \subseteq 2^X$ an ambient family closed under subsets: every subset of a member of $\mathcal P$ belongs to $\mathcal P$. If $\mathcal F \subseteq \mathcal P$ is [$r$-closed](r-closed-families-and-their-lattice.md) and $|F| \le s$ for every $F \in \mathcal F$, then its antichain of inclusion-minimal members satisfies

$$|\min(\mathcal F)| \le s!\,r^s.$$

## Depends on

- [$r$-closed families of an ambient family and their lattice](r-closed-families-and-their-lattice.md)

## Proof depends on

- [Sunflower lemma for sets of at most $l$ elements](sunflower-lemma-for-sets-of-at-most-l-elements.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Section 9.10.1, Lemma 9.32 and its proof, p. 276, which applies the Sunflower Lemma with $l = s$ and $p = r + 1$ to $\min(\mathcal F)$. The lemma's statement puts no condition on $\mathcal P$; the hypothesis that $\mathcal P$ is closed under subsets is the one the proof uses to get the core $E$ of the sunflower into $\mathcal P$, so that $\mathcal F$ being $r$-closed puts $E$ in $\mathcal F$. $\mathrm{Per}_s$ satisfies it.
