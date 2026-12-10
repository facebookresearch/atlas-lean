# Factors-of-i.i.d. and local classical algorithm barrier from OGP

Classical local (factors-of-i.i.d.) algorithms on sparse random graphs and hypergraphs face sharp OGP barriers: at most $(1 + 1/\sqrt{2}) \frac{\ln d}{d}$ (and $(1 + o(1)) \frac{\ln d}{d}$ by multi-OGP) for independent sets on $d$-regular graphs, and strictly below $P(q)$ on random even-$q$ hypergraphs $\mathrm{ER}(q, \lambda, N)$.

A **radius-$r$ local (block factor-of-i.i.d.) algorithm** assigns each vertex $v \in V$ an i.i.d. random label $X_v \sim \mathrm{Unif}[0, 1]$ and outputs a spin $\sigma_v = f(B_r(v), (X_u)_{u \in B_r(v)})$ determined solely by the rooted radius-$r$ neighborhood $B_r(v)$ and its labels, independently of the remainder of the graph.

1. (Independent sets on sparse random $d$-regular graphs, Gamarnik–Sudan 2014 and Rahman–Virág 2017) For random $d$-regular graphs (with $d$ large), the maximum independent-set density is $(2 + o_d(1)) \frac{\ln d}{d}$, whereas every factor-of-i.i.d. algorithm outputs independent sets of density at most $(1 + 1/\sqrt{2}) \frac{\ln d}{d}$ by the 2-overlap OGP (Gamarnik and Sudan 2014) and at most $(1 + o_d(1)) \frac{\ln d}{d}$ (half-optimality) by the multi-overlap OGP (Rahman and Virág 2017, Theorem 1.2).
2. (Hypergraph max-cut barrier, Chen–Gamarnik–Panchenko–Rahman 2019, Theorem 4) For every even $q \ge 4$ there exists $\eta > 0$ such that on the sparse Erdős–Rényi $q$-uniform hypergraph $\mathrm{ER}(q, \lambda, N)$,

$$
\limsup_{\lambda \to \infty} \sup_{r \ge 1} \sup_{f \in \mathcal{F}_r} \limsup_{N \to \infty} \frac{\mathbb{E}\bigl[H_{\lambda, N}(\sigma(f, X))\bigr]}{\sqrt{\lambda} \, N} \le P(q) - \eta,
$$

where $P(q)$ is the ground-state energy density of the mean-field $q$-spin model.

## Depends on

- [Overlap-gap property (OGP) for random spin models](overlap-gap-property-for-random-spin-models.md)
- [Multi-overlap-gap property (m-OGP) in even p-spin models](multi-ogp-in-even-p-spin-models.md)

## Proof depends on

- [Overlap-gap property (OGP) for random spin models](overlap-gap-property-for-random-spin-models.md)
- [Multi-overlap-gap property (m-OGP) in even p-spin models](multi-ogp-in-even-p-spin-models.md)

## Sources

- D. Gamarnik and M. Sudan, *Limits of local algorithms over sparse random graphs*, in Proceedings of the 5th Conference on Innovations in Theoretical Computer Science (ITCS 2014), 369–376, [DOI:10.1145/2554797.2554831](https://doi.org/10.1145/2554797.2554831), [arXiv:1304.1831](https://arxiv.org/abs/1304.1831).
- M. Rahman and B. Virág, *Local algorithms for independent sets are half-optimal*, Annals of Probability 45(3) (2017), 1543–1577, Theorem 1.2, [DOI:10.1214/16-AOP1094](https://doi.org/10.1214/16-AOP1094), [arXiv:1402.0485](https://arxiv.org/abs/1402.0485).
- W.-K. Chen, D. Gamarnik, D. Panchenko, and M. Rahman, *Suboptimality of local algorithms for a class of max-cut problems*, Annals of Probability 47(3) (2019), 1587–1618, Theorem 4 (arXiv), [DOI:10.1214/18-AOP1291](https://doi.org/10.1214/18-AOP1291), [arXiv:1707.05386](https://arxiv.org/abs/1707.05386).
