# Scale-one characterization and power law for the scale function

For every continuous endomorphism $\alpha$ of a tdlc group $G$, $s(\alpha) = 1$ if and only if some compact open subgroup $U \le G$ satisfies $\alpha(U) \le U$, and $s(\alpha^n) = s(\alpha)^n$ for every $n \in \mathbb{N}$.

**Theorem (Willis, 1994, 2001, 2015).** Let $G$ be a totally disconnected locally compact Hausdorff group and let $\alpha \in \mathrm{End}(G)$ be a continuous endomorphism. Then:

1. (**S1**) $s(\alpha) = 1$ if and only if there exists a compact open subgroup $U \le G$ with $\alpha(U) \le U$.
2. (**S2**) $s(\alpha^n) = s(\alpha)^n$ for every nonnegative integer $n \in \mathbb{N}$.

**Proof outline (following Willis, 2015, Propositions 8.1–8.2).** For (S1), $[\alpha(U) : \alpha(U) \cap U] = 1$ holds if and only if $\alpha(U) \subseteq U$, so the minimum over compact open subgroups equals $1$ precisely when some compact open subgroup $U$ is $\alpha$-invariant. For (S2), pick a compact open subgroup $W$ tidy for $\alpha$. By Willis's power stability result (Proposition 8.1), $W$ is also tidy for $\alpha^n$ with $(W_{\alpha^n})_+ = W_+$. Using condition **TB2** (constancy of $[\alpha^{k+1}(W_+) : \alpha^k(W_+)]$),

$$
s(\alpha^n) = [\alpha^n(W_+) : W_+] = \prod_{k=0}^{n-1} [\alpha^{k+1}(W_+) : \alpha^k(W_+)] = [\alpha(W_+) : W_+]^n = s(\alpha)^n.
$$

## Depends on

- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)

## Proof depends on

- [Structure theorem for minimizing subgroups (minimizing iff tidy)](minimizing-subgroups-are-exactly-tidy-subgroups.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)

## Sources

- George A. Willis, *The scale and tidy subgroups for endomorphisms of totally disconnected locally compact groups*, Math. Ann. 361 (2015), 403–442, [DOI 10.1007/s00208-014-1074-y](https://doi.org/10.1007/s00208-014-1074-y); [arXiv:1312.1506v1](https://arxiv.org/abs/1312.1506v1), Propositions 8.1 and 8.2.
- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4, Theorem 4.2(i)–(ii).
