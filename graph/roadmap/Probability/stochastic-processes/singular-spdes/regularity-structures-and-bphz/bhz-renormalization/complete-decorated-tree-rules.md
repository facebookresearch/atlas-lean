# Completeness of a decorated-tree rule under negative extraction

Let $R$ be a subcritical rule. For a node type $N$ and a submultiset $S\subseteq N$, write $\operatorname{replace}(N,S;M_1,\ldots,M_j)$ for the multiset obtained by deleting the $j$ occurrences of $S$ and inserting all the entries of $M_1,\ldots,M_j$. Write $\partial^m N$ for the set of multisets obtained by distributing the multiindex $m$ among the derivative labels of the occurrences of $N$.

For $\tau\in\mathfrak T_-(R)$ and edge $e=(x,y)$, define $\overline N(e)$ recursively. At a leaf $y$ it is $R(t(e))$. At a non-leaf $y$ with child edges $e_1,\ldots,e_j$, it consists of $\operatorname{replace}(N,N(y);M_1,\ldots,M_j)$ for $N(y)\subseteq N\in R(t(e))$ and $M_i\in\overline N(e_i)$. At the root, let $\mathcal M(\rho_\tau)=\prod_i\overline N(e_i)$ for its child edges, with one empty tuple at a leaf.

The rule is extraction-complete if, whenever $\tau\in\mathfrak T_-(R)$, $N\in R(t)$ contains $N(\rho_\tau)$, $(M_i)_i\in\mathcal M(\rho_\tau)$, and $|m|_{\mathfrak s}+|\tau|_{\mathfrak s}<0$, then

$$
\partial^m\operatorname{replace}(N,N(\rho_\tau);(M_i)_i)\subseteq R(t).
$$

A subcritical rule is complete if it is normal and extraction-complete.

## Depends on

- [Subcritical rules for decorated trees](subcritical-decorated-tree-rules.md)

## Sources

- Y. Bruned, M. Hairer, and L. Zambotti, *Algebraic renormalisation of regularity structures*, Invent. Math. 215 (2019), 1039–1156, Definitions 5.18–5.20 and 5.22, (5.14), pp. 1113–1116, [published article](https://doi.org/10.1007/s00222-018-0841-x).
