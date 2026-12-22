# CUSUM loss away from a single change point

Let $f\in\mathbb R^T$ and let $1\le s\le\eta<e\le T$ be integers. Suppose
$f_t=\alpha$ for $s\le t\le\eta$ and $f_t=\beta$ for $\eta<t\le e$, with
$\Delta=|\beta-\alpha|>0$. Write $L=\eta-s+1$ and $R=e-\eta$.
For each integer $s\le b<e$, let $C_b$ be the CUSUM on $[s,e]$:

$$
C_b=\sqrt{\frac{(b-s+1)(e-b)}{e-s+1}}\,(\bar f_{s:b}-\bar f_{b+1:e}),
$$

where bars denote means over the indicated inclusive blocks. Then

$$
C_\eta^2-C_b^2=\Delta^2
\begin{cases}
R(\eta-b)/(e-b),& b\le\eta,\\
L(b-\eta)/(b-s+1),& b>\eta.
\end{cases}
$$

The unique maximizer of $|C_b|$ is $\eta$, and

$$
|C_\eta|=\Delta\sqrt{\frac{LR}{L+R}}
\ge \Delta\sqrt{\frac{\min(L,R)}{2}}.
$$

## Expansion

Separate the residual sum of squares on a block containing both levels from the evaluation of the CUSUM at the true split.

## Depends on

- [CUSUM statistic (opposite sign)](../../../../../Biology/cancer-genomics/post-selection-inference-for-changepoints/cusum.md)

## Proof depends on

- [CUSUM and the two-block least-squares fit](cusum-projection.md)

## Sources

- P. Fryzlewicz, *Wild binary segmentation for multiple change-point detection*, Appendix A, (6), reprint p. 24, for the population contrast convention. The [arXiv:1411.0858v1 listing](https://arxiv.org/abs/1411.0858v1) records publication in *The Annals of Statistics* 42 (2014), 2243–2281 (listing read 2026-12-22). The exact loss formula, uniqueness and explicit peak bound are derived here.
