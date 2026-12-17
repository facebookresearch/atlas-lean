# Diagonal path reconstruction identity on the Nishimori line

Let $n\ge1$ be an integer and let $\Lambda\subset\mathbb Z^3$ be finite with $\{0,\ldots,n\}^3\subseteq\Lambda$. Use the disordered XY model on the Nishimori line at inverse temperature $\beta>0$, with free boundary conditions and zero field. Write $y_n=(n,n,n)$, and let $\mu_n$ be a fixed probability law on paths from $0$ to $y_n$ whose steps are positive coordinate unit vectors. Each path has $3n$ steps. Set $\lambda_\beta=\mathbb E^{XY}_\beta[e^{\mathrm i\omega_{u,v}}]$ for any nearest-neighbor oriented edge $(u,v)$ of the box, where $\mathbb E^{XY}_\beta$ averages the disorder and $\mathrm i^2=-1$. For $\lambda_\beta\ne0$, define

$$
R_{\beta,\mu_n}(\omega)=\lambda_\beta^{-3n}\,\mathbb E_{p\sim\mu_n}\!\left[\prod_{(u,v)\in p} e^{\mathrm i\omega_{u,v}}\right],
$$

where the product follows the edges in their traversal directions and the path expectation keeps $\omega$ fixed. Then

$$
\mathbb E^{XY}_\beta\!\left[\left\langle e^{\mathrm i(\theta(0)-\theta(y_n))}\right\rangle_{\omega,\beta,\Lambda}R_{\beta,\mu_n}(\omega)\right]=1,
$$

where the brackets denote the Gibbs expectation at fixed disorder.

## Depends on

- [The disordered XY model on the Nishimori line](disordered-xy-model-on-the-nishimori-line.md)

## Proof depends on

- [Independence of the edge phases on the Nishimori line](nishimori-edge-phase-independence.md)

## Sources

- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", Journal of Mathematical Physics 63(9) (2022), 093302, doi:10.1063/5.0087024, arXiv:2109.01617v3, §2, proof of Theorem 1.3, Step 1, equations (2.6) and (2.9)–(2.11), p. 11.
