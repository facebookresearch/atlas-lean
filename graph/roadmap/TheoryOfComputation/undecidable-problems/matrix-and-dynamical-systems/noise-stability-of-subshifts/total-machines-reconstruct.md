# A total machine gives reconstruction at every input scale

Let $M$ halt on every finite word over its input alphabet $\Sigma$, and use its planar Toeplitz-input presentation $P_2(M)$. For $n\geq1$, let $\phi(n)$ be the first simulation scale at which decoding and computation have both finished for every word of length at most $n$. This scale is finite. Let $G_n$ be the grid outside the red squares through scale $n$, $\rho_n$ its density, $p_n=4^{n+1}$, and $C_j=2^{2j+1}-1$ the reconstruction margin of simulation scale $j$. Then $X_{P_2(M)}$ is $\rho_n$-almost $p_n$-periodic with $C_{\phi(n)}$-reconstruction.

## Proof idea

An undecoded square still has its color channel frozen. A square that decoded a short word before scale $n$ sits inside a larger macro-tile whose simulation finishes and forces the color to freeze. The margin is taken at that larger scale, while the periodic grid is still the one at scale $n$.

## Depends on

- [The Toeplitz input channel in the totality construction](robinson-input-channel.md)
- [Total codes](../../../computability/totality-problem-for-programs/total-code.md)
- [Local reconstruction off a periodic grid](reconstruction-off-a-grid.md)
- [Finite tile rules for the two blank-input simulations](robinson-blank-input-simulations.md)

## Proof depends on

- [The read-only tape at a finite simulation scale](toeplitz-read-only-tape.md)
- [Alignment inside a clear enhanced Robinson patch](alignment-of-enhanced-robinson-macrotiles.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, Proposition 5.10 and the parameters preceding Lemma 5.3.
