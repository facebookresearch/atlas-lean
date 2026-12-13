# Undirected Schreier coset multigraph of a finite group

Given a finite group $G$, a subgroup $H \le G$, and a finite nonempty symmetric multiset $S$ of elements of $G$, the undirected Schreier coset multigraph $\mathrm{Sch}(G, H, S)$ has right cosets $H \backslash G$ as vertices and edges joining $Hg$ to $Hgs$ for $s \in S$.

Let $G$ be a finite group, let $H \le G$ be a subgroup, and let $S$ be a finite nonempty symmetric multiset of elements of $G$ (meaning each element $s$ and its inverse $s^{-1}$ occur with the same multiplicity in $S$). The _undirected Schreier coset multigraph_ $\mathrm{Sch}(G, H, S)$ is the undirected multigraph whose:

- vertex set is the finite set $H \backslash G = \{Hg : g \in G\}$ of right cosets of $H$ in $G$; and
- edges incident to a vertex $Hg$ are indexed by $s \in S$, with the edge labelled by $s$ connecting $Hg$ to $Hgs$.

## Expansion

Statement prerequisites:

- [Subgroup](../../group-basics/subgroup.md)

## Sources

- S. Hoory, N. Linial, and A. Wigderson, *Expander graphs and their applications*, Bull. Amer. Math. Soc. 43(4) (2006), 439–561, Section 11.1, [DOI: 10.1090/s0273-0979-06-01126-8](https://doi.org/10.1090/s0273-0979-06-01126-8).
- A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Birkhäuser (1994), Chapter 1, [DOI: 10.1007/978-3-0346-0332-4](https://doi.org/10.1007/978-3-0346-0332-4).
