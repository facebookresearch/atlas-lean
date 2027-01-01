# CUSUM and the two-block least-squares fit

Let $T\ge2$ be an integer, $y\in\mathbb R^T$ a real vector and
$1\le s\le b<e\le T$ integer indices. Put
$L=b-s+1$, $R=e-b$ and $n=L+R$. Write $\bar y_{u:v}$ for the mean on
$\{u,\ldots,v\}$. Use the left-minus-right sign for the CUSUM:

$$
C_{s,e}^b(y)=\sqrt{\frac{LR}{n}}\,(\bar y_{s:b}-\bar y_{b+1:e}).
$$

Let $\psi$ have entries $\sqrt{R/(nL)}$ on $[s,b]$, $-\sqrt{L/(nR)}$
on $[b+1,e]$ and zero elsewhere. Then $\sum_t\psi_t=0$,
$\sum_t\psi_t^2=1$ and $C_{s,e}^b(y)=\langle y,\psi\rangle$.

For $s\le t\le e$ let $p_t$ be $\bar y_{s:b}$ if $t\le b$ and
$\bar y_{b+1:e}$ otherwise. The least-squares fit by constants on these two
blocks satisfies $p_t=\bar y_{s:e}+C_{s,e}^b(y)\psi_t$, and

$$
\sum_{t=s}^e(y_t-p_t)^2
=\sum_{t=s}^e(y_t-\bar y_{s:e})^2-\bigl(C_{s,e}^b(y)\bigr)^2.
$$

## Depends on

- [Segment mean](../../../../../Biology/cancer-genomics/post-selection-inference-for-changepoints/segment-mean.md)
- [CUSUM statistic (opposite sign)](../../../../../Biology/cancer-genomics/post-selection-inference-for-changepoints/cusum.md)
- [CUSUM contrast vector (opposite sign)](../../../../../Biology/cancer-genomics/post-selection-inference-for-changepoints/cusum-contrast.md)

## Proof depends on

None.

## Sources

- P. Fryzlewicz, *Wild binary segmentation for multiple change-point detection*, §2, (3), and Appendix A, proof of Lemma A.3, reprint pp. 6 and 28. The [arXiv:1411.0858v1 listing](https://arxiv.org/abs/1411.0858v1) records publication in *The Annals of Statistics* 42 (2014), 2243–2281 (listing read 2026-12-22).
