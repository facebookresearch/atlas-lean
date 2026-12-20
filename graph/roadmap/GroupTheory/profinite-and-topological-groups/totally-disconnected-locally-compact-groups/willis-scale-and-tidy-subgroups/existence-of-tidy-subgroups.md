# Existence of tidy subgroups via Willis's tidying procedure

Every continuous endomorphism $\alpha$ of a totally disconnected locally compact Hausdorff group $G$ admits a tidy compact open subgroup, obtained from any starting compact open subgroup without increasing the index $[\alpha(U) : \alpha(U) \cap U]$.

**Theorem (Willis, 1994, 2015).** Let $G$ be a totally disconnected locally compact Hausdorff group and let $\alpha \in \mathrm{End}(G)$ be a continuous endomorphism. For every compact open subgroup $U \le G$, there exists a compact open subgroup $W \le G$ that is tidy for $\alpha$ and satisfies

$$
[\alpha(W) : \alpha(W) \cap W] \le [\alpha(U) : \alpha(U) \cap U],
$$

with strict inequality whenever $U$ is not already tidy for $\alpha$. In particular, every continuous endomorphism of $G$ admits a tidy compact open subgroup.

## Depends on

- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)

## Proof depends on

- [van Dantzig's theorem](van-dantzig-theorem.md)
- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)

## Expansion

Split out the three-step tidying procedure of Willis (2015): (1) tidying above: forming $U_{-n} = \bigcap_{k=0}^n \alpha^{-k}(U)$ and proving that for sufficiently large $N$, $V = U_{-N}$ satisfies **TA** with $[\alpha(V) : \alpha(V) \cap V] \le [\alpha(U) : \alpha(U) \cap U]$ (strict unless $U$ is already tidy above, Propositions 3.9 and 4.7); (2) constructing the closure $L_V = \overline{\mathcal{L}_V}$ of the subgroup $\mathcal{L}_V$ of elements $x \in G$ having $y \in V_+$ and $m, n \ge 0$ with $\alpha^m(y) = x$ and $\alpha^n(x) \in V_-$, and proving $L_V$ is compact and $\alpha$-stable (Proposition 5.5); and (3) setting $V' = \{x \in V \mid x L_V \subseteq L_V V\}$ and $W = V' L_V$, proving $W$ is compact open, satisfies **TA**, **TB1**, and **TB2**, and strictly lowers the index unless $V$ is already tidy below (Propositions 6.10 and 7.2).

## Sources

- George A. Willis, *The scale and tidy subgroups for endomorphisms of totally disconnected locally compact groups*, Math. Ann. 361 (2015), 403–442, [DOI 10.1007/s00208-014-1074-y](https://doi.org/10.1007/s00208-014-1074-y); [arXiv:1312.1506v1](https://arxiv.org/abs/1312.1506v1), Proposition 3.9, Proposition 4.7, Proposition 5.5, Proposition 6.10, and Proposition 7.2.
- George A. Willis, *The structure of totally disconnected, locally compact groups*, Math. Ann. 300 (1994), no. 2, 341–363, [DOI 10.1007/BF01450491](https://doi.org/10.1007/BF01450491), Section 3.
