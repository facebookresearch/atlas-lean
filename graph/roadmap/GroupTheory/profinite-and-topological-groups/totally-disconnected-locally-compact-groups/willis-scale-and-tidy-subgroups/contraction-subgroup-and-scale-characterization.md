# Contraction subgroup and its characterization via tidy subgroups and scale

For an automorphism $\alpha \in \mathrm{Aut}(G)$ of a tdlc group $G$, the closure of the contraction subgroup $\mathrm{con}(\alpha) = \{x \in G : \alpha^n(x) \to 1\}$ equals $\bigcap \{U_{--} \mid U \text{ tidy for } \alpha\}$, and $s(\alpha^{-1}) > 1$ iff $\overline{\mathrm{con}(\alpha)}$ is non-compact.

**Theorem (Baumgartner–Willis, 2004; Jaworski, 2009).** Let $G$ be a totally disconnected locally compact Hausdorff group, let $\alpha \in \mathrm{Aut}(G)$ be a topological group automorphism, and define the **contraction subgroup** of $\alpha$ by

$$
\mathrm{con}(\alpha) = \bigl\{x \in G \mid \lim_{n \to \infty} \alpha^n(x) = 1\bigr\}.
$$

Then:

1. With $\mathrm{nub}(\alpha) = \bigcap\{U \mid U \text{ tidy for } \alpha\}$, the closure of $\mathrm{con}(\alpha)$ satisfies

    $$
    \overline{\mathrm{con}(\alpha)} = \bigcap\{U_{--} \mid U \le G \text{ is tidy for } \alpha\} = \mathrm{con}(\alpha)\,\mathrm{nub}(\alpha).
    $$

2. $s(\alpha^{-1})$ equals the scale of the restriction of $\alpha^{-1}$ to the closed subgroup $\overline{\mathrm{con}(\alpha)}$.
3. $s(\alpha^{-1}) > 1$ if and only if $\overline{\mathrm{con}(\alpha)}$ is non-compact (equivalently, $\mathrm{con}(\alpha)$ is not relatively compact).

## Depends on

- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)

## Proof depends on

- [Structure theorem for minimizing subgroups (minimizing iff tidy)](minimizing-subgroups-are-exactly-tidy-subgroups.md)
- [Scale-one characterization and power law for the scale function](scale-one-characterization-and-power-law.md)

## Expansion

Split out: (1) definition and compactness of the nub subgroup $\mathrm{nub}(\alpha) = \bigcap\{U \mid U \text{ tidy for } \alpha\}$ (Baumgartner–Willis Proposition 3.24 and Theorem 3.32); (2) the decomposition $U_{--} = \mathrm{con}(\alpha)\,U_0$ and equality of $\overline{\mathrm{con}(\alpha)}$ with both $\mathrm{con}(\alpha)\,\mathrm{nub}(\alpha)$ and $\bigcap\{U_{--} \mid U \text{ tidy}\}$ (Baumgartner–Willis Theorem 3.32; Jaworski Theorem 1); (3) closedness of $\mathrm{con}(\alpha)$ if and only if $\mathrm{nub}(\alpha) = \{1\}$; and (4) restriction of the scale $s(\alpha^{-1})$ to $\overline{\mathrm{con}(\alpha)}$ and the non-compactness criterion (Baumgartner–Willis Corollary 3.30; Caprace–Willis Theorem 4.3).

## Sources

- Udo Baumgartner and George A. Willis, *Contraction groups and scales of automorphisms of totally disconnected locally compact groups*, Israel J. Math. 142 (2004), 221–248, [DOI 10.1007/BF02771534](https://doi.org/10.1007/BF02771534), Corollary 3.30 and Theorem 3.32.
- Wojciech Jaworski, *On contraction groups of automorphisms of totally disconnected locally compact groups*, Israel J. Math. 172 (2009), 1–8, [DOI 10.1007/s11856-009-0059-0](https://doi.org/10.1007/s11856-009-0059-0), Theorem 1.
- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4.1, Theorem 4.3.
