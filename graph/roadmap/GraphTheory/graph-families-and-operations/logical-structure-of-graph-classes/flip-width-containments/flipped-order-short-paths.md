# Short paths between cuts in a flipped order

Let $(V,<)$ be a nonempty finite strict total order, let $k\ge 1$ be an integer, and let $\mathcal P$ be a partition of $V$ into at most $k$ nonempty parts. Obtain a relation $\prec$ by choosing ordered pairs $(A,B)$ of parts of $\mathcal P$, allowing $A=B$, and reversing the truth value of $x<y$ for all $(x,y)\in A\times B$ in each chosen pair. Form the undirected graph on $V$ that joins distinct $x,y$ when $x\prec y$ or $y\prec x$. There is a set $S\subseteq V$ with $|S|\le k$ such that whenever $x,y\in V\setminus S$ and no element of $S$ lies between them, the graph distance from $x$ to $y$ is at most two. One may take $S$ to be the set of order maxima of the parts of $\mathcal P$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Toruńczyk, "Flip-width: Cops and Robber on dense graphs", FOCS (2023), doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Appendix G.2, Lemma G.2.
