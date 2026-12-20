# Scale function of a totally disconnected locally compact group

For a continuous endomorphism $\alpha$ of a totally disconnected locally compact Hausdorff group $G$, the scale $s(\alpha)$ is the minimum positive integer $[\alpha(U) : \alpha(U) \cap U]$ over all compact open subgroups $U \le G$.

**Definition (Willis, 1994, 2015).** Let $G$ be a totally disconnected locally compact Hausdorff topological group, and let $\alpha \in \mathrm{End}(G)$ be a continuous group endomorphism of $G$. For any compact open subgroup $U \le G$, the image $\alpha(U)$ is compact and $\alpha(U) \cap U$ is an open subgroup of $\alpha(U)$, so the subgroup index $[\alpha(U) : \alpha(U) \cap U]$ is a finite positive integer.

The **scale** of $\alpha$ is the positive integer

$$
s(\alpha) = \min\bigl\{[\alpha(U) : \alpha(U) \cap U] \mid U \le G \text{ is a compact open subgroup}\bigr\} \in \mathbb{Z}_{>0}.
$$

A compact open subgroup $U \le G$ is **minimizing** for $\alpha$ if $[\alpha(U) : \alpha(U) \cap U] = s(\alpha)$. For $g \in G$, the **scale of $g$** is $s(g) = s(\alpha_g)$, where $\alpha_g(x) = g x g^{-1}$ is the inner automorphism induced by $g$.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [van Dantzig's theorem](van-dantzig-theorem.md)

## Proof depends on

None.

## Sources

- George A. Willis, *The scale and tidy subgroups for endomorphisms of totally disconnected locally compact groups*, Math. Ann. 361 (2015), 403–442, [DOI 10.1007/s00208-014-1074-y](https://doi.org/10.1007/s00208-014-1074-y); [arXiv:1312.1506v1](https://arxiv.org/abs/1312.1506v1), Section 2, Definition 2.2.
- George A. Willis, *The structure of totally disconnected, locally compact groups*, Math. Ann. 300 (1994), no. 2, 341–363, [DOI 10.1007/BF01450491](https://doi.org/10.1007/BF01450491), Section 2.
- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4.
