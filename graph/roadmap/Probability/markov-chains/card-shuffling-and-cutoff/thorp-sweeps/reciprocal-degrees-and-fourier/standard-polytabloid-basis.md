# The standard polytabloid basis of a Specht module

Let $\lambda$ be a partition of $n$ and let $F$ be a field. The polytabloids of the standard $\lambda$-tableaux, those whose entries increase along rows and down columns, form a basis of $S^\lambda$. In particular $\dim S^\lambda$ is the number of standard $\lambda$-tableaux, in every field.

Its two halves are proved differently. Linear independence uses the order on tabloids under which $\{t\}>\{s\}$ when the greatest number lying in different rows of the two lies in a lower row of $\{t\}$: the leading tabloid of a standard polytabloid determines it. Spanning uses the Garnir relations, stated over the integral Specht module: for a $\lambda$-tableau $t$, a set $X$ of entries of one column and a set $Y$ of entries of the next, the Garnir element built from coset representatives of $S_X\times S_Y$ in $S_{X\cup Y}$ annihilates the polytabloid, and straightening by these relations rewrites any polytabloid in standard ones.

## Depends on

- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)
- [Standard Young tableau (zero-based indexing)](../../../../../Combinatorics/catalan-numbers-lattice-paths/motzkin-numbers/humps-and-peaks-in-motzkin-paths/is-standard-young-tableau.md)

## Sources

- M. Wildon, [*Representation theory of the symmetric group*](https://www.ma.rhul.ac.uk/~uvah099/Maths/Sym/SymGroup2014.pdf), lecture notes, Royal Holloway, University of London, read 12 December 2026: Theorem 6.2, the Standard Basis Theorem, with its remark on the dimension, §6.1 and Definition 6.3 for the independence, and §6.2 with Definition 6.6 for the Garnir relations and the straightening.
