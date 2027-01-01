# Expressible and weakly expressible properties

A property of functions from a finitely generated abelian group to a finite abelian group is expressible when it is the set of solutions of finitely many functional equations, each asking that shifted values of the function, moved by given sets, partition a given set; it is weakly expressible when it is what remains of such a set of solutions after some of the functions are forgotten.

Throughout, $G$ is a finitely generated [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) and $H$ is a finite abelian group. For $A \subseteq H$ and $y \in H$ write $y + A = \{y + a : a \in A\}$.

- A *$(G, H)$-property* is a set $P$ of functions $\alpha \colon G \to H$. A function *obeys* $P$ when it belongs to $P$, and $P$ is *satisfiable* when some function obeys it.
- A *system of functional equations with subsets* for $(G, H)$ is given by a natural number $M$ and, for each $i = 1, \dots, M$, a natural number $J_i$, a set $E'_i \subseteq H$, elements $h_{i,1}, \dots, h_{i,J_i}$ of $G$ and sets $E_{i,1}, \dots, E_{i,J_i} \subseteq H$. A function $\alpha \colon G \to H$ *solves* the system when, for every $i \in \{1, \dots, M\}$ and every $x \in G$, the sets $\alpha(x + h_{i,j}) + E_{i,j}$ with $j = 1, \dots, J_i$ are pairwise disjoint and their union is $E'_i$.
- A $(G, H)$-property is *expressible* when it is the set of solutions of some system of functional equations with subsets for $(G, H)$.

Let $(H_u)_{u \in U}$ be finite abelian groups indexed by a finite set $U$. A *$(G, (H_u)_{u \in U})$-property* is a set of tuples $(\alpha_u)_{u \in U}$ of functions $\alpha_u \colon G \to H_u$; a tuple is identified with the function $x \mapsto (\alpha_u(x))_{u \in U}$ from $G$ to $\prod_{u \in U} H_u$, so that the property is a $(G, \prod_{u \in U} H_u)$-property. It is *satisfiable* when some tuple obeys it, and *expressible* when it is expressible as a $(G, \prod_{u \in U} H_u)$-property.

Let $U^*$ be a second finite index set, disjoint from $U$, and let $P^*$ be a $(G, (H_u)_{u \in U \cup U^*})$-property. The *existential quantification* of $P^*$ is the $(G, (H_u)_{u \in U})$-property obeyed by a tuple $(\alpha_u)_{u \in U}$ exactly when some tuple $(\alpha_u)_{u \in U \cup U^*}$ that extends it obeys $P^*$. A $(G, (H_u)_{u \in U})$-property is *weakly expressible* when it is the existential quantification of an expressible property.

As input of an algorithm, a weakly expressible property is given by a *witness*: the index sets $U$ and $U^*$, the groups $H_u$ for $u \in U \cup U^*$, and a system of functional equations with subsets for $(G, \prod_{u \in U \cup U^*} H_u)$ whose set of solutions is a property $P^*$ with the given property as its existential quantification. This encoding is chosen here (the source fixes none): when $G = \mathbb{Z}^d \times G_1$ with $G_1$ a finite abelian group, each finite abelian group is given as a product of cyclic groups, elements by their coordinates and finite sets by lists of elements, as on the page on [translational tilings](translational-tilings-by-finitely-many-tiles.md).

## Depends on

- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Definition 6.1 (pp. 33–35), with the disjoint-union notation of Section 1.5 (pp. 6–7) used in its functional equations (6.1), and the generation in finite time of the system witnessing weak expressibility in Theorem 6.4 (p. 36), in the numbering of that version.
