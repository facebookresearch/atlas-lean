# Structure theorem for minimizing subgroups (minimizing iff tidy)

A compact open subgroup $W$ of a tdlc group $G$ minimizes $[\alpha(W) : \alpha(W) \cap W]$ for a continuous endomorphism $\alpha$ if and only if $W$ is tidy for $\alpha$, in which case $s(\alpha) = [\alpha(W_+) : W_+]$.

**Theorem (Willis, 1994, 2001, 2015).** Let $G$ be a totally disconnected locally compact Hausdorff group and let $\alpha \in \mathrm{End}(G)$ be a continuous endomorphism. A compact open subgroup $W \le G$ is minimizing for $\alpha$ if and only if $W$ is tidy for $\alpha$. Moreover, for every tidy subgroup $W$ of $\alpha$,

$$
s(\alpha) = [\alpha(W) : \alpha(W) \cap W] = [\alpha(W_+) : W_+],
$$

and for a tidy-above subgroup $W$, tidiness below (**TB1** and **TB2**) is equivalent to closedness of $W_{--} = \bigcup_{n \ge 0} \alpha^{-n}(W_-)$.

## Depends on

- [Scale function of a totally disconnected locally compact group](scale-function-of-a-tdlc-endomorphism.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)

## Proof depends on

- [Existence of tidy subgroups via Willis's tidying procedure](existence-of-tidy-subgroups.md)
- [Willis tidy subgroup](willis-tidy-subgroups.md)

## Expansion

Split out: (1) minimizing implies tidy directly from the strict index drop in the tidying procedure (Willis 2015 Proposition 7.2); (2) equivalence of conditions **TB1**+**TB2** with closedness of $W_{--}$ for tidy-above subgroups (Proposition 6.12); (3) accumulation-point characterization of $W_+$ and $W_-$ for tidy subgroups (Proposition 7.3); (4) stability of tidiness under finite intersections: if $W^{(1)}$ and $W^{(2)}$ are tidy for $\alpha$ then $W^{(1)} \cap W^{(2)}$ is tidy for $\alpha$ (Lemma 7.4 and Proposition 7.5); and (5) index equality $[\alpha(W^{(1)}_+) : W^{(1)}_+] = [\alpha(W^{(2)}_+) : W^{(2)}_+]$ for any two tidy subgroups, proving every tidy subgroup attains $s(\alpha)$ (Proposition 7.6 and Theorem 7.7).

## Sources

- George A. Willis, *The scale and tidy subgroups for endomorphisms of totally disconnected locally compact groups*, Math. Ann. 361 (2015), 403–442, [DOI 10.1007/s00208-014-1074-y](https://doi.org/10.1007/s00208-014-1074-y); [arXiv:1312.1506v1](https://arxiv.org/abs/1312.1506v1), Proposition 6.12, Proposition 7.5, Proposition 7.6, and Theorem 7.7.
- George A. Willis, *Further properties of the scale function on a totally disconnected group*, J. Algebra 237 (2001), no. 1, 142–164, [DOI 10.1006/jabr.2000.8584](https://doi.org/10.1006/jabr.2000.8584), Theorem 3.1.
- Pierre-Emmanuel Caprace and George A. Willis, *A totally disconnected invitation to locally compact groups*, Proceedings of the ICM 2022, EMS Press (2023); [arXiv:2110.05991v1](https://arxiv.org/abs/2110.05991v1), Section 4, Theorem 4.1.
