# Iterative diagonal replacement bounds for 2D Burgers and AKPZ resolvents

The Schur-complement operators in the finite-chaos resolvent recursion are bounded, with alternating inequality direction, by explicit diagonal logarithmic multipliers whose comparison constants remain positive and finite through arbitrarily many recursion steps.

For the regularized 2D AKPZ equation, let $\mathcal{H}_m^N$ be the recursively defined Schur-complement operators and $S_m^N$ the diagonal multipliers of Cannizzaro–Erhard–Toninelli, Definition 3.3. For every $k\ge 0$ and $\delta>0$, there are constants $c^+_{2k+1}>1$ and $c^-_{2k+2}<1$, independent of the resolvent parameter $\mu$ and the Fourier cutoff $N$, such that

$$
\mathcal{H}_{2k+1}^N\le c^+_{2k+1}(-\mathcal{L}_0)S_{2k+1}^N,
\qquad
\mathcal{H}_{2k+2}^N\ge c^-_{2k+2}(-\mathcal{L}_0)S_{2k+2}^N.
$$

The constants can be chosen so that both parity subsequences converge to positive finite limits.

For the regularized 2D stochastic Burgers equation and every $\delta\in(0,1)$, the corresponding operators satisfy

$$
\mathcal{H}_{2k+3}^N\le c_{2k+3}\bigl((-\mathcal{L}_0^{\mathfrak{w}})S_{2k+3}^N+f_{2k+3}(\mathcal{N})(-\mathcal{L}_0)\bigr)
$$

and

$$
\mathcal{H}_{2k+2}^N\ge c_{2k+2}(-\mathcal{L}_0^{\mathfrak{w}})S_{2k+2}^N-(\mathcal{N}+k)^{-(1+\delta)}(-\mathcal{L}_0),
$$

where $\mathcal{N}$ is the number operator. The odd constants are greater than $1$, the even constants are less than $1$, and both parity subsequences converge to finite positive limits. Thus the diagonal estimates propagate through the continued-fraction recursion while the off-diagonal terms remain controlled errors.

## Depends on

- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)
- [Diagonal multiplier comparison for the 2D Burgers and AKPZ creation operators](diagonal-multiplier-comparison-for-burgers-and-akpz.md)
- [Off-diagonal resolvent bounds for the 2D Burgers and AKPZ creation operators](off-diagonal-resolvent-bounds-for-burgers-and-akpz.md)

## Proof depends on

- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)
- [Diagonal multiplier comparison for the 2D Burgers and AKPZ creation operators](diagonal-multiplier-comparison-for-burgers-and-akpz.md)
- [Off-diagonal resolvent bounds for the 2D Burgers and AKPZ creation operators](off-diagonal-resolvent-bounds-for-burgers-and-akpz.md)

## Sources

- G. Cannizzaro, D. Erhard, and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, Theorem 3.4 and Remark 3.5, [Wiley](https://doi.org/10.1002/cpa.22108).
- L. A. Haunschmid-Sibitz, *Scaling Limits and Critical Phenomena in Interacting Particle Systems*, PhD thesis, TU Wien (2024), Chapter 3 (joint with D. De Gaspari), Theorem 3.4.5 and Remark 3.4.6, [TU Wien](https://repositum.tuwien.at/handle/20.500.12708/201133).
