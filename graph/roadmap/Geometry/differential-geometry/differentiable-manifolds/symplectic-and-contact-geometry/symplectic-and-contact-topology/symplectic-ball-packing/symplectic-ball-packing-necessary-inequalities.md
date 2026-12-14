# Necessary capacity inequalities for higher-dimensional ball packing

Fix integers $n\ge3$, $k\ge1$, a real $R>0$ and $r_i>0$ for $i=1,\dots,k$. In $\mathbb C^n$ use the standard form $\omega(v,w)=\sum_j(\Re v_j\Im w_j-\Im v_j\Re w_j)$ and capacity $\pi\sum_j|z_j|^2$. A packing is given by smooth topological embeddings defined on open neighborhoods of each closed capacity-$r_i$ ball, with derivative pulling back $\omega$ to itself throughout those neighborhoods. Their closed-ball images are disjoint for every pair of distinct indices and lie inside the open capacity-$R$ ball.

If a packing exists, then $\sum_i r_i^n\le R^n$ and $r_i+r_j<R$ for every distinct $i,j$.

## Remarks

The pairwise inequality is Gromov's two ball theorem, which the source states as: "Given $n\in\mathbb{Z}_{\geq 1}$ and $R_{1},R_{2},R\in\mathbb{R}_{>0}$, any symplectic embedding $B^{2n}(R_{1})\bigsqcup B^{2n}(R_{2})\overset{s}{\hookrightarrow}{\operatorname{int}}(B^{2n}(R))$ must satisfy $R_{1}+R_{2}<R$." (Theorem 1.1, citing [Gro85]), where "$B^{2n}(R)$ denote[s] the closed $2n$-dimensional symplectic ball of area $R$" (abstract). The volume inequality, in its weak form, is classical: "Classically, note that any symplectic embedding $\bigsqcup\limits_{i=1}^{k}B^{2n}(R_{i})\overset{s}{\hookrightarrow}{\operatorname{int}}(B^{2n}(R))$ must satisfy $\sum\limits_{i=1}^{k}R_{i}^{n}\leq R^{n}$, since symplectic embeddings preserve the standard volume form $\tfrac{1}{n!}\omega_{\operatorname{std}}^{\wedge n}$." (Section 1). The source calls the two inequalities the "(volume obstruction)" and the "(two ball obstruction)" (Conjecture A). The source's Conjecture A lists the volume obstruction with strict inequality.

## Depends on

- Standard symplectic form, smooth neighbourhood embeddings of closed balls and capacity normalization.
- [Closed symplectic balls and capacity normalization](closed-symplectic-ball.md)
- [Symplectic packings of closed balls](symplectic-packing-of-closed-balls.md)

## Proof depends on

- Volume preservation and the pairwise capacity obstruction for two disjoint source balls.
- [Volume obstruction for higher-dimensional symplectic ball packing](symplectic-ball-packing-volume-obstruction.md), for $\sum_i r_i^n\le R^n$
- [Pairwise capacity obstruction for higher-dimensional symplectic ball packing](symplectic-ball-packing-pairwise-obstruction.md), for $r_i+r_j<R$

## Expansion

The volume obstruction and the pairwise obstruction each have a page of their own (under Proof depends on), and the statement is their conjunction. What remains is the proof of [Gromov's two-ball theorem](gromov-two-ball-theorem.md), on which the pairwise obstruction rests; its Expansion names the steps.

## Sources

- K. Siegel and Y. Yao, "On symplectic packing problems in higher dimensions", *Math. Ann.* 392 (2025), 5361–5392, <https://doi.org/10.1007/s00208-025-03221-7>. Locators and quotations are those of arXiv:2312.13224v1, <https://arxiv.org/abs/2312.13224>.
- M. Gromov, "Pseudo holomorphic curves in symplectic manifolds", *Invent. Math.* 82 (1985), 307–347, <https://doi.org/10.1007/BF01388806>, as recalled by Siegel and Yao (Theorem 1.1).
