# Willis tidy subgroup

A compact open subgroup $U$ of a tdlc group $G$ is tidy for a continuous endomorphism $\alpha$ if it factors as $U = U_+ U_-$ (tidy above), $U_{++} = \bigcup_{n \ge 0} \alpha^n(U_+)$ is closed, and $[\alpha^{n+1}(U_+) : \alpha^n(U_+)]$ is constant (tidy below).

**Definition (Willis, 1994, 2015).** Let $G$ be a totally disconnected locally compact Hausdorff group, let $\alpha \in \mathrm{End}(G)$ be a continuous endomorphism, and let $U \le G$ be a compact open subgroup. Write $\alpha^{-n}(S) = \{x \in G \mid \alpha^n(x) \in S\}$ for the preimage under $\alpha^n$, and define the subgroups

$$
U_+ = \bigl\{x \in U \mid \exists (x_n)_{n \in \mathbb{N}} \subseteq U \text{ with } x_0 = x \text{ and } \alpha(x_{n+1}) = x_n \; \forall n \ge 0\bigr\},
$$

$$
U_- = \bigl\{x \in U \mid \alpha^n(x) \in U \text{ for all } n \in \mathbb{N}\bigr\},
$$

$$
U_{++} = \bigcup_{n \ge 0} \alpha^n(U_+), \qquad U_{--} = \bigcup_{n \ge 0} \alpha^{-n}(U_-).
$$

(When $\alpha$ is an automorphism, $U_+ = \bigcap_{n \ge 0} \alpha^n(U)$ and $U_- = \bigcap_{n \ge 0} \alpha^{-n}(U)$.)

1. $U$ is **tidy above** for $\alpha$ (condition **TA**) if $U = U_+ U_-$.
2. $U$ is **tidy below** for $\alpha$ if (**TB1**) $U_{++}$ is closed in $G$ and (**TB2**) the sequence of indices $\bigl([\alpha^{n+1}(U_+) : \alpha^n(U_+)]\bigr)_{n \in \mathbb{N}}$ is constant.
3. $U$ is **tidy** for $\alpha$ if it is both tidy above and tidy below for $\alpha$.

## Depends on

- [Topological group](../../../../Topology/topological-groups/topological-group.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [van Dantzig's theorem](van-dantzig-theorem.md)

## Proof depends on

None.

## Sources

- George A. Willis, *The scale and tidy subgroups for endomorphisms of totally disconnected locally compact groups*, Math. Ann. 361 (2015), 403–442, [DOI 10.1007/s00208-014-1074-y](https://doi.org/10.1007/s00208-014-1074-y); [arXiv:1312.1506v1](https://arxiv.org/abs/1312.1506v1), Section 2, Definition 2.3; Section 6, Definition 6.11; Section 7, Definition 7.1.
- George A. Willis, *The structure of totally disconnected, locally compact groups*, Math. Ann. 300 (1994), no. 2, 341–363, [DOI 10.1007/BF01450491](https://doi.org/10.1007/BF01450491), Section 2.
- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4, Theorem 4.1.
