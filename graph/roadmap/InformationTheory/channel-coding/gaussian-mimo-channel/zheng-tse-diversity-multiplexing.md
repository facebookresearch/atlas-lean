# Zheng–Tse diversity–multiplexing tradeoff

For the coherent i.i.d. Rayleigh fading channel with M transmit and N receive antennas, the optimal diversity gain at a positive multiplexing gain r is the piecewise-linear function joining the points (k, (M-k)(N-k)).

**Theorem (Zheng–Tse, 2003).** Fix positive integers $M$ (transmit antennas), $N$ (receive antennas) and $T$ (block length). Consider the quasi-static channel $Y = \sqrt{\mathrm{SNR}/M}\, H X + W$ over a block of length $T$, with $H \in \mathbb{C}^{N \times M}$ having i.i.d. $\mathcal{CN}(0, 1)$ entries, constant over the block and known to the receiver only, and $W \in \mathbb{C}^{N \times T}$ with i.i.d. $\mathcal{CN}(0, 1)$ entries independent of $H$ and $X$. A *scheme* is a family of codebooks $\mathcal{C}(\mathrm{SNR}) \subset \mathbb{C}^{M \times T}$ with the average power constraint $\frac{1}{|\mathcal{C}|} \sum_{X \in \mathcal{C}} \lVert X \rVert_F^2 \le MT$, rate $R(\mathrm{SNR}) = \frac1T \log_2 \lvert \mathcal{C}(\mathrm{SNR}) \rvert$ and maximum-likelihood average error probability $P_e(\mathrm{SNR})$. It achieves multiplexing gain $r$ and diversity gain $d$ if $\lim_{\mathrm{SNR} \to \infty} R(\mathrm{SNR})/\log_2 \mathrm{SNR} = r$ and $\lim_{\mathrm{SNR} \to \infty} \log P_e(\mathrm{SNR})/\log \mathrm{SNR} = -d$. For $0 < r \le \min(M, N)$ let $d^*(r)$ be the supremum of the diversity gains of schemes achieving multiplexing gain $r$. If $T \ge M + N - 1$, then for every $0 < r \le \min(M, N)$, $d^*(r)$ is given by the piecewise-linear function connecting the points

$$
\bigl(k,\ (M - k)(N - k)\bigr), \qquad k = 0, 1, \ldots, \min(M, N).
$$

In particular $d^*(\min(M, N)) = 0$ and $\lim_{r \downarrow 0} d^*(r) = MN$; the endpoint value $MN$ at $r = 0$ is understood as this limit, since schemes with a bounded number of codewords are excluded by $r > 0$.

## Expansion

The error probability at high SNR is dominated by the outage event $\{\log_2 \det(I + \tfrac{\mathrm{SNR}}{M} H H^{*}) < R(\mathrm{SNR})\}$ evaluated at the actual rate $R(\mathrm{SNR}) \approx r \log_2 \mathrm{SNR}$. Writing the eigenvalues of $HH^{*}$ as $\mathrm{SNR}^{-\alpha_i}$ and using the Wishart joint eigenvalue density, a Laplace-principle computation gives the outage exponent as the stated piecewise-linear function. A Gaussian random-coding argument conditioned on the channel realization shows codes of length $T \ge M + N - 1$ achieve the outage exponent, and a Fano-type argument shows that no scheme beats it.

Key unstated prerequisites needed before this node is ready for formalization:

- Outage probability and its high-SNR exponent.
- Joint eigenvalue density of complex Wishart matrices and Laplace-method asymptotics.
- Gaussian random coding error bounds conditioned on the channel realization.

## Depends on

- [Capacity of the Gaussian MIMO channel by water-filling](capacity-of-the-gaussian-mimo-channel-by-water-filling.md)

## Proof depends on

- [Capacity of the Gaussian MIMO channel by water-filling](capacity-of-the-gaussian-mimo-channel-by-water-filling.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Differential entropy of a centred normal law](../../entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)

## Sources

- L. Zheng and D. N. C. Tse, "Diversity and multiplexing: a fundamental tradeoff in multiple-antenna channels", *IEEE Transactions on Information Theory* 49(5) (2003), 1073–1096, [doi:10.1109/TIT.2003.810646](https://doi.org/10.1109/TIT.2003.810646) (main theorem).
