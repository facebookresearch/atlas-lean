# Minuscule weights

Let $P$ be the weight lattice of a finite-type Cartan datum with roots $\Phi$. A weight $\lambda\in P$ is **minuscule** when $\langle\alpha^\vee,\lambda\rangle\in\{-1,0,1\}$ for every root $\alpha\in\Phi$, where $\alpha^\vee$ is its coroot. The definition includes zero. A minuscule weight is **dominant minuscule** if its pairings with the simple coroots are nonnegative.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)

## Expansion

- Define a Cartan datum $(A, P, \Pi, P^\vee, \Pi^\vee)$ over $I = \{1, \dots, n\}$ as a quintuple consisting of a generalized Cartan matrix $A = (a_{ij})_{i,j \in I}$, a free abelian group $P$ (the weight lattice), a $\mathbb{Q}$-linearly independent subset $\Pi = \{\alpha_i \mid i \in I\} \subset P$ (simple roots), the coweight lattice $P^\vee = \operatorname{Hom}_{\mathbb{Z}}(P, \mathbb{Z})$ with canonical pairing $\langle \cdot, \cdot \rangle \colon P^\vee \times P \to \mathbb{Z}$, and simple coroots $\Pi^\vee = \{h_i \in P^\vee \mid i \in I\}$ satisfying $\langle h_i, \alpha_j \rangle = a_{ij}$ for all $i, j \in I$ and admitting fundamental weights $\Lambda_i \in P$ with $\langle h_j, \Lambda_i \rangle = \delta_{j,i}$ for all $i, j \in I$ (Park, 2020, arXiv:1909.00313v3, Section 1.1, pp. 2–3).

Still to attach: the weight lattice, its pairing with coroots and the choice of simple roots.

## Sources

- E. Park, [*Cyclotomic Quiver Hecke Algebras Corresponding to Minuscule Representations*](https://arxiv.org/pdf/1909.00313v3), §1.1, p. 3 (dominant integral weights), and §1.2, p. 3, last paragraph before diagram (1.2).
- G. Benkart, C. Klivans and V. Reiner, [*Chip Firing on Dynkin Diagrams and McKay Quivers*](https://arxiv.org/pdf/1601.06849v2), §3.5, Definition 3.9, p. 12 (the pairing condition on the weight lattice).
- arXiv:1909.00313v3 (2020), read; published as E. Park, "Cyclotomic quiver Hecke algebras corresponding to minuscule representations", *Journal of the Korean Mathematical Society* 57 (2020), no. 6, 1373–1388.
