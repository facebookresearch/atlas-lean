# The standard polytabloid basis of a Specht module

Throughout, $\lambda$ is a partition of $n$, $M^\lambda$ is the complex permutation module on the row tabloids of shape $\lambda$ with the Hermitian inner product making the tabloids orthonormal, $C(t)$ is the column stabilizer of a $\lambda$-tableau $t$, $b_t=\sum_{h\in C(t)}\operatorname{sgn}(h)h$, the polytabloid is $e(t)=\{t\}b_t$, and $S^\lambda\subseteq M^\lambda$ is their span, as in [the board model](../occupied-board-specht-model.md), where it is written $V_\lambda$. The source states these results over an arbitrary field; only the complex case is recorded here.

The polytabloids of the standard $\lambda$-tableaux, those whose entries increase along rows and down columns, form a basis of $S^\lambda$. Hence $\dim S^\lambda$ is the number of standard $\lambda$-tableaux, a count [given combinatorially](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count.md).

Its two halves are proved differently. Linear independence uses the order on tabloids under which $\{t\}>\{s\}$ when the greatest number lying in different rows of the two lies in a lower row of $\{t\}$: the leading tabloid of a standard polytabloid determines it. Spanning uses the Garnir relations over the integral Specht module: for a $\lambda$-tableau $t$, a set $X$ of entries of column $i$ and a set $Y$ of entries of column $i+1$ with $|X|+|Y|>\lambda'_i$, the Garnir element $G_{X,Y}$ built from coset representatives of $S_X\times S_Y$ in $S_{X\cup Y}$ satisfies $e(t)G_{X,Y}=0$; ordering the column standard tableaux by the column in which their greatest differing entry sits, these relations rewrite each $e(s)$ as an integral combination of standard polytabloids.

## Depends on

- [Tabloid Specht modules and all-copy subgroups on occupied boards](../occupied-board-specht-model.md)
- [Standard Young tableau (zero-based indexing)](../../../../../Combinatorics/catalan-numbers-lattice-paths/motzkin-numbers/humps-and-peaks-in-motzkin-paths/is-standard-young-tableau.md)

## Sources

- M. Wildon, [*Representation theory of the symmetric group*](https://www.ma.rhul.ac.uk/~uvah099/Maths/Sym/SymGroup2014.pdf), lecture notes dated first term 2011/12 and revised October 2013, in the file `SymGroup2014.pdf` whose PDF was produced on 5 April 2018; read 12 December 2026: Theorem 6.2, the Standard Basis Theorem, with §6.1 and Definition 6.3 for the independence; Definition 6.6, Theorem 6.8 with its hypothesis $|X|+|Y|>\lambda'_i$, Definition 6.9 and Lemma 6.10 for the Garnir relations and the straightening; and Corollary 6.13 for the dimension.
