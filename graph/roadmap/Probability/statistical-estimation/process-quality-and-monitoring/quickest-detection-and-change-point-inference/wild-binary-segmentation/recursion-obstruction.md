# A local obstruction to recovery by wild binary segmentation

Let $X=f+\varepsilon\in\mathbb R^T$ with integer $T\ge2$, and fix integers
$0=\eta_0<\cdots<\eta_{N+1}=T$, where $N\ge0$. The signal $f$ is constant
on each $(\eta_{i-1},\eta_i]$ and the jumps
$\Delta_i=|f_{\eta_i+1}-f_{\eta_i}|$ are positive for $1\le i\le N$.
Put $\delta=\min_{1\le i\le N+1}(\eta_i-\eta_{i-1})$.
Choose error radii $0\le r_i<\delta/3$ for the jumps, set $r_0=r_{N+1}=0$
and put $H=\max_{1\le i\le N}\Delta_i\sqrt{r_i}$, or $H=0$ if $N=0$.

Fix a finite list of integer intervals $[s_m,e_m]$ with $1\le s_m<e_m\le T$.
For each jump $i$ require a pair $(s_m,e_m)\in I_i\times I_{i+1}$, where
$I_k$ consists of the integers in the closed middle third of $[\eta_{k-1},\eta_k]$.
For $1\le s\le b<e\le T$ write

$$
C_{s,e}^b(y)=\sqrt{\frac{(b-s+1)(e-b)}{e-s+1}}\,(\bar y_{s:b}-\bar y_{b+1:e}),
$$

using inclusive block means. Suppose $|C_{s,e}^b(\varepsilon)|\le\lambda$
for every such triple, with $\lambda\ge0$. Require $\zeta\ge\lambda+\sqrt{2}\,H$
for the threshold, and when $N\ge1$ require in addition

$$
\zeta<\sqrt{\delta/6}\min_{1\le i\le N}\Delta_i-\lambda.
$$

Start with $(0,T]$. On $(a,c]$ choose a pair $(m,b)$ maximizing
$|C_{s_m,e_m}^b(X)|$ over $a<s_m\le b<e_m\le c$, breaking ties arbitrarily.
Stop on this segment if there is no pair or the maximum is at most $\zeta$.
Otherwise record $b$ and recurse on $(a,b]$ and $(b,c]$ with the same list.

If the sorted output does not consist of exactly $N$ cuts $b_1<\cdots<b_N$
with $|b_i-\eta_i|\le r_i$ for every $i$, then some recursive call on $(a,c]$
records a split $(m,b)$ with all the following properties:

- For some $0\le i<j\le N+1$ with $j\ge i+2$, the boundaries satisfy $|a-\eta_i|\le r_i$ and $|c-\eta_j|\le r_j$.
- For every $i<k<j$ one has $|b-\eta_k|>r_k$.
- With $A=\sqrt{\delta/6}\max_{i<k<j}\Delta_k$, the winning interval satisfies

    $$
    |C_{s_m,e_m}^b(X)|\ge A-\lambda,\qquad |C_{s_m,e_m}^b(f)|\ge A-2\lambda.
    $$

In particular, for $N=0$ there are no cuts.

## Expansion

Separate the winning-score bound on segments with an interior jump, the stopping bound on segments between consecutive matched boundaries, and the induction on the number of intervening jumps.

## Depends on

- [CUSUM statistic (opposite sign)](../../../../../Biology/cancer-genomics/post-selection-inference-for-changepoints/cusum.md)
- [Isolation of change points by random intervals](middle-third-isolation.md)

## Proof depends on

- [CUSUM and the two-block least-squares fit](cusum-projection.md)
- [CUSUM loss away from a single change point](single-jump-cusum.md)

## Sources

- P. Fryzlewicz, *Wild binary segmentation for multiple change-point detection*, §2, (3), §3.3, WildBinSeg without augmentation, and Appendix A, definition of $D_T^M$ and (18), reprint pp. 6, 11–12 and 31–32, for the contrast, interval and splitting conventions. The [arXiv:1411.0858v1 listing](https://arxiv.org/abs/1411.0858v1) records publication in *The Annals of Statistics* 42 (2014), 2243–2281 (listing read 2026-12-22). The deterministic failure criterion with individual error radii is derived here; an empty candidate set means no split.
