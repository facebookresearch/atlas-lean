# Continuity of the scale function on a tdlc group

On any totally disconnected locally compact Hausdorff group $G$, if a compact open subgroup $U$ is tidy for conjugation by $g \in G$, then $U$ is tidy for every $h \in U g U$ with $s(h) = s(g)$; hence $g \mapsto s(g)$ is locally constant and continuous into discrete $\mathbb{Z}_{>0}$.

**Theorem (Willis, 1994).** Let $G$ be a totally disconnected locally compact Hausdorff group and let $s \colon G \to \mathbb{Z}_{>0}$ be the inner scale function $s(g) = s(\alpha_g)$ where $\alpha_g(x) = g x g^{-1}$. If a compact open subgroup $U \le G$ is tidy for $g \in G$, then $U$ is tidy for every element $h$ in the open double coset $U g U$, and

$$
s(h) = s(g) \qquad \text{for all } h \in U g U.
$$

Consequently, $s \colon G \to \mathbb{Z}_{>0}$ is locally constant, hence continuous when $\mathbb{Z}_{>0}$ carries the discrete topology.

## Depends on

- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Structure theorem for minimizing subgroups (minimizing iff tidy)](minimizing-subgroups-are-exactly-tidy-subgroups.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)

## Expansion

Split out Willis (1994) Theorem 3 and Corollary 4: (1) writing $h = u_1 g u_2$ with $u_1, u_2 \in U$ yields $h U h^{-1} = u_1 (g U g^{-1}) u_1^{-1}$, so $[h U h^{-1} : h U h^{-1} \cap U] = s(g)$; (2) using the double-coset factorization $U g^m U g^n U = U g^{m+n} U$ ($m, n \ge 0$) derived from **TA** for $g$ to construct $U_{+,h}$ and $U_{-,h}$ satisfying **TA** ($U = U_{+,h} U_{-,h}$) for $h$; (3) proving closedness of $U_{++,h}$ and constancy of the step indices **TB2** (equivalently closedness of $U_{--,h}$ via the minimizing-iff-tidy equivalence); and (4) concluding $s(h) = [h U h^{-1} : h U h^{-1} \cap U] = s(g)$ on the open neighborhood $U g U$ of $g$.

## Sources

- George A. Willis, *The structure of totally disconnected, locally compact groups*, Math. Ann. 300 (1994), no. 2, 341–363, [DOI 10.1007/BF01450491](https://doi.org/10.1007/BF01450491), Theorem 3 and Corollary 4.
- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4, Theorem 4.2.
