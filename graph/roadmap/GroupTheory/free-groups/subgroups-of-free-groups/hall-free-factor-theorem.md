# Marshall Hall's free-factor theorem

Let $F$ be a free group and $H\le F$ a finitely generated subgroup. There are a finite-index subgroup $K\le F$ containing $H$ and a subgroup $L\le K$ such that the inclusions induce an isomorphism $H\ast L\cong K$. Thus $H$ is a free factor of a finite-index subgroup of $F$. The rank of $F$ is not required to be finite.

## Depends on

- [Free group](../free-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Free product of monoids and groups](../free-products/free-product.md)

## Proof depends on

- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Index of a subgroup](../../group-basics/cosets-index-and-normality/subgroup-index.md)

## Expansion

- Define, for a set $\Lambda$, the rose $X$ as the graph with one vertex $b$ and one loop $x_\lambda$ for each $\lambda\in\Lambda$ (Torres, 2021, proof of Theorem 2.13, p. 7).
- Prove that the fundamental group $\pi_1(X,b)$ of the rose is free on the classes of the loops $x_\lambda$ (used without proof in Torres, 2021, proof of Theorem 2.13, p. 7).
- Prove that for every subgroup $A\le\pi_1(X,b)$ there is a connected covering $p\colon(\tilde X,\tilde b)\to(X,b)$ with $p_*\pi_1(\tilde X,\tilde b)=A$ (used without proof in Torres, 2021, proof of Theorem 2.13, p. 7).
- Prove that if $A=p_*\pi_1(\tilde X,\tilde b)$ is [finitely generated](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md), then $\tilde X$ has a finite connected subgraph $Y$ containing $\tilde b$ for which the inclusion induces an isomorphism $\pi_1(Y,\tilde b)\to\pi_1(\tilde X,\tilde b)$ (used without proof in Torres, 2021, proof of Theorem 2.13, p. 7).
- Prove that, labelling each edge of such a finite $Y$ by the loop of $X$ it covers, one can add a set $E$ of labelled edges between vertices of $Y$ so that every vertex of $Z=Y\cup E$ has exactly one outgoing and one incoming edge with each label (stated without proof in Torres, 2021, proof of Theorem 2.13, p. 7).
- Prove that if every vertex of such a graph $Z=Y\cup E$ has exactly one outgoing and one incoming edge with each label, then $p|_Y$ extends to a finite-sheeted covering $q\colon Z\to X$ that sends each edge to the loop of its label (stated without proof in Torres, 2021, proof of Theorem 2.13, pp. 7–8).
- Prove that the image $q_*\pi_1(Z,\tilde b)$ of a finite-sheeted covering $q\colon(Z,\tilde b)\to(X,b)$ of connected graphs has finite [index](../../group-basics/cosets-index-and-normality/subgroup-index.md) in $\pi_1(X,b)$ (used without proof in Torres, 2021, proof of Theorem 2.13, p. 8).
- Prove that if $T$ is a maximal tree of a connected graph $Z$, then $\pi_1(Z,\tilde b)$ is free on classes indexed by the edges of $Z$ not in $T$ (used without proof in Torres, 2021, paragraph before Theorem 2.16, p. 8).
- Prove that if $T$ is a maximal tree of a connected graph $Y$ and $Z=Y\cup E$ is obtained by adding edges between vertices of $Y$, then $T$ is a maximal tree of $Z$ (stated without proof in Torres, 2021, paragraph before Theorem 2.16, p. 8).
- Prove that if $T$ is a maximal tree of both $Y$ and $Z=Y\cup E$, then the inclusions induce $\pi_1(Z,\tilde b)\cong\pi_1(Y,\tilde b)\ast F(E)$, with $F(E)$ free on $E$ (Torres, 2021, paragraph before Theorem 2.16, p. 8).

## Sources

- George D. Torres, *Combinatorial Group Theory*, Spring 2021, [author-hosted notes](https://web.ma.utexas.edu/users/gdavtor/notes/comb_group_theory.pdf), Theorem 2.16 and the preceding proof.
