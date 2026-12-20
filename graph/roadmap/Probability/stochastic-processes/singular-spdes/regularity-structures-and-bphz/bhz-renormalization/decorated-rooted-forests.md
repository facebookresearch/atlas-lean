# Decorated rooted forests for regularity structures

Fix a finite set of edge types $L$ and a dimension $d\ge 1$. A typed rooted forest $F$ is a finite disjoint union of rooted non-plane trees with edge types $t:E_F\to L$; orient each edge from the parent to the child. A subforest $A\subseteq F$ may select isolated vertices and need not contain every edge between selected vertices. Each component is rooted at its vertex nearest the root of the component of $F$ that contains it.

A colouring is a map $c:N_F\sqcup E_F\to\mathbb N$ such that the endpoints of an edge of nonzero colour have that same colour. Write $F_i$ for the subforest of colour $i>0$ and $E_c=\bigcup_{i>0}E_{F_i}$. A decorated forest is an isomorphism class of tuples

$$
(F,c,\mathfrak n,\mathfrak o,\mathfrak e),\qquad
\mathfrak n:N_F\to\mathbb N^d,\quad
\mathfrak o:N_F\to\mathbb Z^d\oplus\mathbb Z(L),\quad
\mathfrak e:E_F\to\mathbb N^d,
$$

where $\mathfrak o$ vanishes on vertices of colour zero, $\mathfrak e$ vanishes on $E_c$, and $\mathbb Z(L)$ is the free abelian group on $L$. Isomorphisms preserve roots, types, colours, and all three decorations. The product is disjoint union with the induced decorations, with the empty forest as its unit. An ordinary decorated rooted tree has one component and $c=\mathfrak o=0$.

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, §§2.1–2.2, Definitions 2.3 and 2.5, pp. 1052–1055, and (3.5), pp. 1062–1063, [published article](https://doi.org/10.1007/s00222-018-0841-x).
