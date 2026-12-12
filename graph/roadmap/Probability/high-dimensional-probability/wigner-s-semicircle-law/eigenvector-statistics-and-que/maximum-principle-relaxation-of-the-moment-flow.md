# Maximum principle relaxation of the eigenvector moment flow, as a statement

Let $n\in\mathbb N$ and let $f$ solve the eigenvector moment flow with initial matrix $H_0$ and eigenvalue path $\boldsymbol\lambda$ in the good set $A(\mathbf q,\omega,\xi,\nu,N)$ for some $\nu>2$. Let $t=N^{-1/4+\delta}$ with $\delta\in(n\omega/2,1/4]$, and assume $\omega>\xi$ and $n\omega<1/2$. Then for every $\varepsilon>0$ and all large enough $N$,

$$\sup_{\boldsymbol\eta:\,N(\boldsymbol\eta)=n}|f_t(\boldsymbol\eta)-1|\le CN^{n\omega+\varepsilon-2\delta},$$

with $C$ depending on $\varepsilon,\omega,\delta,n$ and not on $\mathbf q$.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)

## Proof depends on

- The local spectral averaging step, which expresses averages of $f_t$ over eigenvalues in a window $\eta\gg N^{-1}$ through $\langle\mathbf q,\operatorname{Im}G(z)\mathbf q\rangle$ and the isotropic local law, and the parabolic maximum principle applied at a configuration where $f_t-1$ is extremal, with the generator's jumps split into short- and long-range parts. This graph has no pages for either step.

## Expansion

Break the proof down: state the averaging estimate for $f_t$ over a spectral window, then the short- and long-range splitting of the generator, then the differential inequality the maximum satisfies and the integration that yields the exponent $n\omega+\varepsilon-2\delta$.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §4, Theorem 4.3 with (4.9) and the good sets (4.5) and (4.7). The published version's numbering and text were not checked.
