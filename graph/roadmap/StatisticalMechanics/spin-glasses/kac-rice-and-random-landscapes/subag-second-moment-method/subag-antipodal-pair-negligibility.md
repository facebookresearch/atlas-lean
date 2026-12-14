# Negligibility of coincident and antipodal critical-point pairs

When the expected critical-point count diverges, pairs at overlap $1$ or $-1$ are negligible in the second moment, so restricting the overlap to $(-1,1)$ does not change the asymptotics.

Let $p\ge3$, let $B\subset\mathbb R$ be a finite union of non-degenerate open intervals, and let $[\operatorname{Crt}_N(B,I)]_2$ be the ordered critical-point pair counter from the two-point Kac–Rice page. Then

$$
[\operatorname{Crt}_N(B,[-1,1])]_2=\operatorname{Crt}_N(B)^2.
$$

The difference

$$
[\operatorname{Crt}_N(B,[-1,1])]_2-[\operatorname{Crt}_N(B,(-1,1))]_2
$$

counts ordered pairs $\sigma=\pm\sigma'$ with both energies in $NB$ and is at most $2\operatorname{Crt}_N(B)$.

**Lemma (Subag, 2017, Remark 17).** If $\mathbb E[\operatorname{Crt}_N(B)]\to\infty$, then

$$
\frac{\mathbb E[[\operatorname{Crt}_N(B,(-1,1))]_2]}
{\mathbb E[\operatorname{Crt}_N(B)^2]}
\longrightarrow1.
$$

## Depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): $\operatorname{Crt}_N(B)$ and overlap
- [Two-point Kac–Rice on a fixed-overlap manifold](subag-two-point-kac-rice-on-overlap-manifold.md): the ordered pair counter $[\operatorname{Crt}_N(B,I)]_2$

## Proof depends on

- [Pure spherical p-spin Hamiltonian and critical-point counters](../pure-spherical-p-spin-hamiltonian.md): the bound by twice the one-point count

## Sources

- E. Subag, "The complexity of spherical $p$-spin models—A second moment approach", *The Annals of Probability* 45 (2017), 3385–3450, [doi:10.1214/16-AOP1139](https://doi.org/10.1214/16-AOP1139); [arXiv:1504.02251v2](https://arxiv.org/abs/1504.02251v2), Remark 17 and Eq. (6.1).
