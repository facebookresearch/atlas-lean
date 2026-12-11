# Möller's spectral-radius formula for the scale function

For every continuous endomorphism $\alpha$ of a tdlc group $G$ and every compact open subgroup $V \le G$, the scale is given by the spectral-radius limit of $[\alpha^n(V) : V \cap \alpha^n(V)]^{1/n}$ as $n \to \infty$.

**Theorem (Möller, 2002; Willis, 2015).** Let $G$ be a totally disconnected locally compact Hausdorff group, let $\alpha \in \mathrm{End}(G)$ be a continuous endomorphism, and let $V \le G$ be any compact open subgroup. Then the limit exists and satisfies

$$
s(\alpha) = \lim_{n \to \infty} \bigl[\alpha^n(V) : V \cap \alpha^n(V)\bigr]^{1/n}.
$$

**Proof (following Willis, 2015, Proposition 8.3).** Let $W \le G$ be a compact open subgroup tidy for $\alpha$, and set $U = V \cap W$, which has finite index in both $V$ and $W$. For any nested compact open subgroups $U \le V$, decomposing $[\alpha^n(V) : U \cap \alpha^n(U)]$ in two ways gives

$$
[V : U]^{-1}[\alpha^n(V) : V \cap \alpha^n(V)] \le [\alpha^n(U) : U \cap \alpha^n(U)] \le [V : U]^2 [\alpha^n(V) : V \cap \alpha^n(V)]
$$

because $[\alpha^n(V) : \alpha^n(U)] \le [V : U]$ and $[V \cap \alpha^n(V) : U \cap \alpha^n(U)] \le [V : U]^2$. Applying this comparison to both $V$ and $W$ yields positive constants $M_1, M_2$ independent of $n$ such that

$$
M_1 [\alpha^n(W) : W \cap \alpha^n(W)] \le [\alpha^n(V) : V \cap \alpha^n(V)] \le M_2 [\alpha^n(W) : W \cap \alpha^n(W)]
$$

for all $n \ge 1$. Because $W$ is tidy for $\alpha$ and hence for $\alpha^n$, $[\alpha^n(W) : W \cap \alpha^n(W)] = s(\alpha)^n$. Taking $n$-th roots and letting $n \to \infty$ yields the formula.

## Depends on

- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)

## Proof depends on

- [Structure theorem for minimizing subgroups (minimizing iff tidy)](minimizing-subgroups-are-exactly-tidy-subgroups.md)
- [Scale-one characterization and power law for the scale function](scale-one-characterization-and-power-law.md)

## Sources

- George A. Willis, *The scale and tidy subgroups for endomorphisms of totally disconnected locally compact groups*, Math. Ann. 361 (2015), 403–442, [DOI 10.1007/s00208-014-1074-y](https://doi.org/10.1007/s00208-014-1074-y); [arXiv:1312.1506v1](https://arxiv.org/abs/1312.1506v1), Proposition 8.3.
- Rögnvaldur G. Möller, *Structure theory of totally disconnected locally compact groups via graphs and permutations*, Canad. J. Math. 54 (2002), 795–827, Theorem 7.7, [DOI 10.4153/CJM-2002-031-5](https://doi.org/10.4153/CJM-2002-031-5).
- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4, Theorem 4.2(ii).
