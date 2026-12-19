# The dihedral group of cluster automorphisms in non-simply-laced type

Let $\mathcal A$ be a coefficient-free cluster algebra over $\mathbb Z$, of rank $n>1$, with indecomposable skew-symmetrizable exchange matrix and non-simply-laced finite Dynkin type. Here $n$ counts exchangeable variables in a seed. A **cluster automorphism** is a $\mathbb Z$-algebra automorphism $f$ for which there exists a labeled seed with cluster $\mathbf x$ such that $f(\mathbf x)$ is a cluster and $f$ commutes with mutation there. More precisely, mutating at any $x_i\in\mathbf x$ and then applying $f$ gives the same cluster entries as first applying $f$ and mutating at $f(x_i)$.

Choose a bipartite seed with exchange matrix $B=(b_{ij})$ and label its cluster variables by the negative simple roots. Write $x_\beta$ for the cluster variable indexed by the almost positive root $\beta$; these roots are the positive roots together with the negatives of the simple roots $\alpha_i$. Use the two vertex signs of the bipartite seed: if $b_{ij}>0$, then $i$ has sign $+$ and $j$ has sign $-$. For the Cartan matrix $(a_{ij})$ of the seed, the simple reflection $s_i$ sends $\alpha_j$ to $\alpha_j-a_{ij}\alpha_i$. On almost positive roots, $\sigma_i$ fixes $-\alpha_j$ for $j\ne i$ and acts elsewhere by $s_i$. Let $\tau_+$ and $\tau_-$ be the products of the $\sigma_i$ over the positive and negative vertices, respectively; the factors within each product commute.

Each assignment $x_\beta\mapsto x_{\tau_\pm(\beta)}$ induces a cluster automorphism $f_\pm$ that changes the exchange matrix of the chosen seed from $B$ to $-B$. Such an automorphism is called *inverse* in the source. These two automorphisms generate the full cluster automorphism group, which is isomorphic to $\langle\tau_+,\tau_-\rangle$ acting on the almost positive roots.

Write $D_m$ for the dihedral group **with $2m$ elements**. The group and its order in each type are:

| Dynkin type | Cluster automorphism group | Order |
|---|---|---|
| $B_n$ or $C_n$, $n\ge2$ | $D_{n+1}$ | $2(n+1)$ |
| $F_4$ | $D_7$ | $14$ |
| $G_2$ | $D_4$ | $8$ |

## Depends on

- [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) and [Seed mutation without frozen variables](../seed-mutation-and-the-laurent-phenomenon/seed-mutation.md), for the mutation compatibility in the definition.
- [Finite type criterion for cluster algebras](../finite-cluster-variables-iff.md), for finite type in the coefficient-free setting. Chang–Zhu, §2.2 (v2, pp. 6–7), give the bipartite labeling, the simple reflections and the root-indexed variables used here.
- [Dihedral group](../../../GroupTheory/group-basics/products-and-standard-examples/dihedral-group.md), for the order convention.

## Proof depends on

- Chang–Zhu, Lemma 2.19 and Theorem 3.1 (v2, pp. 9, 11–12): the exchange-matrix criterion for a cluster automorphism and the action of the two root involutions on the bipartite belt.
- Chang–Zhu, §3.2, Lemma 3.4 and Theorem 3.5 (v2, pp. 15–17), use folding to identify the full group in these types. Lemma 2.15 and Table 1 (p. 8) give the dihedral orders.

## Expansion

Formalize the two induced automorphisms of Theorem 3.1 and the group identification in Theorem 3.5(3), keeping the action on roots distinct from an arbitrary symmetry of the exchange graph.

## Sources

- W. Chang and B. Zhu, [*Cluster automorphism groups of cluster algebras of finite type*](https://doi.org/10.1016/j.jalgebra.2015.09.045), *Journal of Algebra* **447** (2016), 490–515. Locators for [arXiv:1506.01950v2](https://arxiv.org/pdf/1506.01950v2): standing assumptions p. 3, §2.2 and Table 1 pp. 6–8, Definition 2.18 p. 9, Theorem 3.1 pp. 11–12 and Theorem 3.5(3) p. 17. Chang and Zhu recall the coefficient-free definition from Assem, Schiffler and Shramchenko and the piecewise-linear root involutions from Fomin and Zelevinsky.
