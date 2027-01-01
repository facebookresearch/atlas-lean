# Isolation of change points by random intervals

Fix integers $0=\eta_0<\eta_1<\cdots<\eta_N<\eta_{N+1}=T$ with $N\ge1$.
Put $d_i=\eta_i-\eta_{i-1}$ for $1\le i\le N+1$ and suppose
$\delta=\min_i d_i\ge2$. Let

$$
I_i=\mathbb Z\cap[\eta_{i-1}+d_i/3,\,\eta_{i-1}+2d_i/3].
$$

For a positive integer $M$, draw $M$ pairs $(s_m,e_m)$ independently and
uniformly from the integer pairs $1\le s<e\le T$. Let $D$ be the event that
for every $1\le i\le N$ there is an $m$ with $(s_m,e_m)\in I_i\times I_{i+1}$.
Such an interval isolates the change after $\eta_i$: it contains no other
change point, and $\eta_i-s_m$ and $e_m-\eta_i$ are both at least $\delta/3$.
Then

$$
\mathbb P(D^c)\le \frac{T}{\delta}\left(1-\frac{\delta^2}{9T^2}\right)^M.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Fryzlewicz, *Wild binary segmentation for multiple change-point detection*, Appendix A, proof of Theorem 3.2, definition of $D_T^M$ and the bound immediately before (17), reprint p. 31. The [arXiv:1411.0858v1 listing](https://arxiv.org/abs/1411.0858v1) records publication in *The Annals of Statistics* 42 (2014), 2243–2281 (listing read 2026-12-22).
