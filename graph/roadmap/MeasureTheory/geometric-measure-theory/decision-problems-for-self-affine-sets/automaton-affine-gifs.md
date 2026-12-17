# Affine graph-directed system of a multi-tape automaton

Fix $d\ge 1$, a finite nonempty state set $Q$, and finite tape alphabets $A_k$ of size $b_k\ge 2$ for $1\le k\le d$. Choose a digit bijection $\delta_k:A_k\to\{0,\ldots,b_k-1\}$ for each tape. The automaton has a finite set of transitions $e=(q,r,(w_1,\ldots,w_d))$, with $q,r\in Q$ and each $w_k$ a nonempty finite word over $A_k$; assume every state is the source of at least one transition. The associated affine graph-directed system has vertex set $Q$ and one directed edge from $q$ to $r$ for each such transition, allowing loops and parallel edges. Writing $w_k=w_{k,1}\cdots w_{k,m_k}$ with $m_k\ge 1$, assign to that edge the map $f_e:[0,1]^d\to[0,1]^d$ given by

$$
(f_e(x))_k=b_k^{-m_k}x_k+\sum_{j=1}^{m_k}\delta_k(w_{k,j})b_k^{-j}\qquad (1\le k\le d).
$$

The same formula extends each map to $\mathbb R^d$ as an affine contraction with rational coefficients.

## Depends on

- [Multigraphs with loops and parallel edges](../../../GraphTheory/algebraic-graph-theory/part-01/cycle-continuous-maps/fgraph.md)

## Proof depends on

None.

## Sources

- T. Jolivet and J. Kari, "Undecidable properties of self-affine sets and multi-tape automata", Mathematical Foundations of Computer Science 2014 (MFCS 2014), LNCS 8634, Springer, 2014, doi:10.1007/978-3-662-44522-8_30; arXiv:1401.0705v2, Section 3, Definition 3.1 and its digit conventions.
