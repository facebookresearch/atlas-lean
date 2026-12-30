# The dihedral group of cluster automorphisms in non-simply-laced type

Let $\mathcal A$ be a coefficient-free cluster algebra over $\mathbb Z$, of rank $n>1$, with indecomposable skew-symmetrizable exchange matrix and non-simply-laced finite Dynkin type. Here $n$ counts exchangeable variables in a seed. The **Cartan counterpart** of an exchange matrix $B=(b_{ij})$ is the matrix $A(B)=(a_{ij})$ with $a_{ii}=2$ and $a_{ij}=-|b_{ij}|$ for $i\ne j$. $\mathcal A$ has finite Dynkin type $X$ when some seed of $\mathcal A$ has a Cartan counterpart that is a Cartan matrix of finite type, of Cartan–Killing type $X$; the type is non-simply-laced when $X$ is $B_n$, $C_n$, $F_4$ or $G_2$. A **cluster automorphism** is a $\mathbb Z$-algebra automorphism $f$ for which there exists a labeled seed with cluster $\mathbf x$ such that $f(\mathbf x)$ is a cluster and $f$ commutes with mutation there. More precisely, mutating at any $x_i\in\mathbf x$ and then applying $f$ gives the same cluster entries as first applying $f$ and mutating at $f(x_i)$.

A seed is **bipartite** when each index $i$ can be given a sign $\pm$ so that $b_{ij}>0$ implies that $i$ has sign $+$ and $j$ has sign $-$. Choose a bipartite seed with cluster $\mathbf x=(x_1,\dots,x_n)$ and exchange matrix $B=(b_{ij})$. Its Cartan counterpart $A(B)=(a_{ij})$ is a Cartan matrix of finite type, of the Dynkin type of $\mathcal A$; let $\alpha_1,\dots,\alpha_n$ be the simple roots of its root system. The almost positive roots are the positive roots together with the negative simple roots $-\alpha_i$. Label the cluster variables by them: $x_{-\alpha_i}=x_i$, and for a positive root $\beta=\sum_j c_j\alpha_j$, $x_\beta$ is the unique cluster variable whose Laurent expansion in $\mathbf x$, written as $P/\prod_j x_j^{d_j}$ with $P$ a polynomial divisible by no $x_j$, has $d_j=c_j$ for every $j$. Use the two vertex signs of the bipartite seed. The simple reflection $s_i$ sends $\alpha_j$ to $\alpha_j-a_{ij}\alpha_i$. On almost positive roots, $\sigma_i$ fixes $-\alpha_j$ for $j\ne i$ and acts elsewhere by $s_i$. Let $\tau_+$ and $\tau_-$ be the products of the $\sigma_i$ over the positive and negative vertices, respectively; the factors within each product commute.

Each assignment $x_\beta\mapsto x_{\tau_\pm(\beta)}$ induces a cluster automorphism $f_\pm$ that changes the exchange matrix of the chosen seed from $B$ to $-B$. Such an automorphism is called *inverse* in the source. These two automorphisms generate the full cluster automorphism group, which is isomorphic to $\langle\tau_+,\tau_-\rangle$ acting on the almost positive roots.

Write $D_m$ for the dihedral group **with $2m$ elements**. The group and its order in each type are:

| Dynkin type | Cluster automorphism group | Order |
|---|---|---|
| $B_n$ or $C_n$, $n\ge2$ | $D_{n+1}$ | $2(n+1)$ |
| $F_4$ | $D_7$ | $14$ |
| $G_2$ | $D_4$ | $8$ |

## Depends on

- [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md) and [Seed mutation without frozen variables](../seed-mutation-and-the-laurent-phenomenon/seed-mutation.md), for the mutation compatibility in the definition.
- [Skew-symmetrizable integer matrix](../seed-mutation-and-the-laurent-phenomenon/is-skew-symmetrizable.md), for the hypothesis on the exchange matrix.
- [Finite type criterion for cluster algebras](../finite-cluster-variables-iff.md), for finiteness of the set of cluster variables in the coefficient-free setting; the classification by Cartan type that defines the Dynkin type has no page yet (see `## Expansion`). Chang–Zhu, §2.2 (v2, pp. 6–7), give the bipartite labeling, the simple reflections and the root-indexed variables used here.
- [Dihedral group](../../../GroupTheory/group-basics/products-and-standard-examples/dihedral-group.md), for the order convention.

## Proof depends on

- Chang–Zhu, Lemma 2.19 and Theorem 3.1 (v2, pp. 9, 11–12): the exchange-matrix criterion for a cluster automorphism and the action of the two root involutions on the bipartite belt.
- Chang–Zhu, §3.2, Lemma 3.4 and Theorem 3.5 (v2, pp. 15–17), use folding to identify the full group in these types. Lemma 2.15 and Table 1 (p. 8) give the dihedral orders.

## Expansion

Formalize the two induced automorphisms of Theorem 3.1 and the group identification in Theorem 3.5(3), keeping the action on roots distinct from an arbitrary symmetry of the exchange graph. A good expansion links pages for:

- the root system of a finite-type Cartan matrix, its simple reflections and its almost positive roots;
- the Cartan counterpart of an exchange matrix;
- the classification of finite-type cluster algebras by Cartan type, and the labeling of cluster variables by almost positive roots (Chang–Zhu, eq. (8), v2 p. 6);
- bipartite seeds;
- for the proof: the exchange-matrix criterion for a cluster automorphism (Chang–Zhu, Lemma 2.19, v2 p. 9), folding (Lemma 3.4, v2 p. 17) and the cluster automorphism groups in simply-laced finite type.

## Sources

- W. Chang and B. Zhu, [*Cluster automorphism groups of cluster algebras of finite type*](https://doi.org/10.1016/j.jalgebra.2015.09.045), *Journal of Algebra* **447** (2016), 490–515. Locators for [arXiv:1506.01950v2](https://arxiv.org/pdf/1506.01950v2): standing assumptions p. 3, §2.2 and Table 1 pp. 6–8 (Cartan counterpart eq. (4) and root labeling eq. (8), p. 6), Definition 2.18 p. 9, bipartite seed p. 11, Theorem 3.1 pp. 11–12 and Theorem 3.5(3) p. 17. Chang and Zhu recall the coefficient-free definition from Assem, Schiffler and Shramchenko and the piecewise-linear root involutions from Fomin and Zelevinsky.
- Chang and Zhu, as above, Corollary 3.6(1), for the Cartan counterpart of a bipartite seed being a Cartan matrix of finite type of the algebra's Dynkin type (not read; unverified).
- Fomin and Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math. 154 (2003), Theorem 1.9, for the labeling of cluster variables by almost positive roots through their denominators, as recalled in Chang–Zhu, eq. (8) (not read; unverified).
