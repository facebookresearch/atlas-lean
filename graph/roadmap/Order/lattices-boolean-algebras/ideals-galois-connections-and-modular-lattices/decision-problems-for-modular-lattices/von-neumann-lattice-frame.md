# Von Neumann frames in modular lattices

Let $L$ be a modular lattice, with join $\vee$ and meet $\wedge$, and let $n\ge 3$ be an integer. An $n$-frame $\mathbf a$ in $L$ consists of elements $a_1,\ldots,a_n$, one element $a_{ij}$ for each $1\le i<j\le n$ (written also as $a_{ji}$), and elements $a_\bot,a_\top$. For $I\subseteq\{1,\ldots,n\}$ put $a_I=\bigvee_{i\in I}a_i$ if $I$ is nonempty and $a_\varnothing=a_\bot$. The frame axioms are $a_{\{1,\ldots,n\}}=a_\top$ and $a_I\wedge a_J=a_{I\cap J}$ for all such subsets $I,J$. In addition, for all distinct $i,j$ one requires $a_i\vee a_j=a_i\vee a_{ij}$ and $a_i\wedge a_{ij}=a_\bot$, and for all pairwise distinct $i,j,k$ one requires

$$a_{ik}=(a_i\vee a_k)\wedge(a_{ij}\vee a_{jk}).$$

A frame of a bounded lattice with named bottom $0$ and top $1$ additionally has $a_\bot=0$ and $a_\top=1$.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, Yasuyuki Tsukamoto and Martin Ziegler, "On the consistency problem for modular lattices and related structures", International Journal of Algebra and Computation 26(8) (2016), 1573–1595, doi:10.1142/S0218196716500697; arXiv:1607.03315v1, Section 3, p. 6, definition preceding Lemma 6.
