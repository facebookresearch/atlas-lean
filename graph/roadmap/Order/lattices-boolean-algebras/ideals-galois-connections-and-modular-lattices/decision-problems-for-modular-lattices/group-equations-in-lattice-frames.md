# Group equations translate into equations on a lattice frame

Let $\pi(\mathbf x)$ be a finite conjunction of equations between group terms, built from multiplication, inverse, the identity, and the distinct variables $\mathbf x=(x_1,\ldots,x_k)$, where $k\ge 1$. Let $\mathbf z$ be a list of fresh, pairwise distinct variables, one for each coordinate of a $4$-frame. There is an algorithm that takes $\pi$ and outputs a finite conjunction $\pi^\#(\mathbf x,\mathbf z)$ of equations between lattice terms built using join and meet. For every modular lattice $L$, a tuple $\mathbf g=(g_1,\ldots,g_k)$ in $L$ and a tuple $\mathbf a$ indexed by $\mathbf z$ satisfy $\pi^\#$ exactly when $\mathbf a$ is a $4$-frame, each $g_i$ lies in $G(L,\mathbf a)$, the assignment $x_i\mapsto g_i$ satisfies $\pi$ in that group, and

$$a_{12}\wedge\bigwedge_{i=1}^{k}g_i=a_\bot.$$

In the language with named bottom $0$ and top $1$, adjoining $z_\bot=0$ and $z_\top=1$ restricts the equivalence to frames of the whole lattice.

## Depends on

- [Modular lattice](../modularity-of-a-lattice/modular-lattice.md)
- [Von Neumann frames in modular lattices](von-neumann-lattice-frame.md)
- [The common complements of two frame axes form a group](frame-group-multiplication.md)

## Proof depends on

None.

## Sources

- Christian Herrmann, Yasuyuki Tsukamoto and Martin Ziegler, "On the consistency problem for modular lattices and related structures", International Journal of Algebra and Computation 26(8) (2016), 1573–1595, doi:10.1142/S0218196716500697; arXiv:1607.03315v1, Section 3, Lemma 6(iv), pp. 6–9, and Section 4, Lemma 7, final clause, p. 9.
