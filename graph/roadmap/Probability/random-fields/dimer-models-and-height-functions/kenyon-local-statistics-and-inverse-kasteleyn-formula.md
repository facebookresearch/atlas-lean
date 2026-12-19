# Kenyon's determinantal local-statistics theorem for planar bipartite dimers

In any finite planar bipartite weighted dimer model with nonzero partition function, the edge inclusion probabilities form a determinantal point process governed by the inverse Kasteleyn matrix $K^{-1}$.

Let $G = (W \sqcup B, E)$ be a finite connected planar simple bipartite graph with $|W| = |B| = n \ge 1$, positive edge weights $\mathrm{wt} : E \to (0, \infty)$, and $Z(G, \mathrm{wt}) > 0$. Let $K = K_{W,B}$ be an $n \times n$ Kasteleyn-weighted white-to-black adjacency matrix, so that $|\det(K)| = Z(G, \mathrm{wt}) > 0$ and $K$ is invertible.

Then for every $k \in \{1, \dots, n\}$ and every collection of $k$ distinct edges $e_1 = (w_1, b_1), \dots, e_k = (w_k, b_k) \in E$ with distinct white endpoints $w_1, \dots, w_k \in W$ and distinct black endpoints $b_1, \dots, b_k \in B$, the probability that all $k$ edges belong to a Boltzmann-distributed random dimer configuration $M \sim \mathbb{P}_{G, \mathrm{wt}}$ is

$$
\mathbb{P}_{G, \mathrm{wt}}\bigl(e_1, \dots, e_k \in M\bigr) = \left(\prod_{j=1}^k K(w_j, b_j)\right) \det\Bigl(K^{-1}(b_r, w_s)\Bigr)_{1 \le r, s \le k}.
$$

If two edges in the set share an endpoint, the inclusion probability is $0$.

## Depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)

## Proof depends on

- [Kasteleyn's Pfaffian and determinant theorem for planar dimer models](kasteleyn-pfaffian-and-determinant-theorem.md)

## Sources

- R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33 (1997), 591–618, [Numdam](https://www.numdam.org/item/AIHPB_1997__33_5_591_0/), Theorem 1 (and Section 2).
- R. Kenyon, *Lectures on dimers*, in *Statistical Mechanics*, IAS/Park City Math. Ser. 16, Amer. Math. Soc. (2009), 191–230, [AMS](https://doi.org/10.1090/pcms/016/04), Section 3.
