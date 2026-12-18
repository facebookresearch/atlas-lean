# Exact decimation renormalization group of the 1D Ising chain

Summing out every odd spin in a periodic $2N$-site one-dimensional zero-field Ising chain with coupling $K > 0$ produces an exact $N$-site Ising chain with renormalized coupling $\tanh K' = \tanh^2 K$, proving absence of a finite-temperature critical fixed point.

Let $N \ge 1$, fix dimensionless coupling $K > 0$ ($K = \beta J$), and consider the zero-field one-dimensional Ising chain on the periodic ring $\mathbb{Z} / (2N\mathbb{Z})$ with partition function

$$
Z_{2N}(K) = \sum_{\sigma \in \{-1, +1\}^{2N}} \exp\Big(K \sum_{j=1}^{2N} \sigma_j \sigma_{j+1}\Big).
$$

**Theorem (Nelson–Fisher, 1975).**

1. (Exact $b = 2$ decimation identity.) Summing independently over the $N$ odd-indexed spins $\sigma_{2j-1} \in \{-1, +1\}$ (each sitting between even neighbors $\tau_{j-1} = \sigma_{2j-2}$ and $\tau_j = \sigma_{2j}$, with cyclic indexing $\tau_0 = \tau_N$) uses the exact identity

$$
2 \cosh\big(K(\tau_{j-1} + \tau_j)\big) = \big(4 \cosh(2K)\big)^{1/2} \exp\big(K' \tau_{j-1} \tau_j\big),
$$

where the renormalized coupling $K' = R(K) > 0$ is uniquely defined by

$$
\tanh K' = \tanh^2 K,
\qquad \text{equivalently} \qquad
K' = \frac{1}{2} \log \cosh(2K).
$$

Consequently, the partition function satisfies $Z_{2N}(K) = (4 \cosh(2K))^{N/2} Z_N(K')$, and the free energy per spin $f(K) = -\lim_{M\to\infty} M^{-1} \log Z_M(K)$ obeys the exact RG equation

$$
f(K) = -\frac{1}{2} \log\big(2 \sqrt{\cosh(2K)}\big) + \frac{1}{2}\, f(K').
$$

2. (RG fixed points and flow.) On $[0, +\infty]$, $R$ has exactly two fixed points: $K^* = 0$ (stable, $T = \infty$) and $K^* = +\infty$ (unstable, $T = 0$). For every finite $K \in (0, \infty)$, $0 < R(K) < K$ and $R^{(n)}(K) \to 0$ as $n \to \infty$, confirming absence of any finite-temperature phase transition in 1D.

## Depends on

- [Partition function of the periodic Ising chain](../../exact-solutions/chain-z.md): $Z_N(K)$ on the ring of $N$ sites, at coupling $K$, zero field and inverse temperature $1$
- [Free energy per spin of the Ising chain](../../exact-solutions/free-energy.md): $f(K)$, at zero field and inverse temperature $1$

## Proof depends on

- [Transfer-matrix solution of the Ising chain](../../exact-solutions/transfer-matrix-solution-of-the-ising-chain.md): explicit free energy $f(K) = -\log(2\cosh K)$ matching the RG fixed-point equation

## Sources

- D. R. Nelson and M. E. Fisher, "Soluble renormalization groups and scaling fields for low-dimensional Ising systems", *Annals of Physics* 91 (1975), 226–274, §2, [doi:10.1016/0003-4916(75)90284-5](https://doi.org/10.1016/0003-4916(75)90284-5).
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 3, §3.1, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
