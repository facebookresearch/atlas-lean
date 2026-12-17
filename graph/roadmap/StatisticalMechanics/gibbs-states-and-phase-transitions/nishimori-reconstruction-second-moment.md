# Second-moment bound for diagonal Nishimori reconstruction

For every integer $n\ge1$, fix a probability law $\mu_n$ on paths in $\mathbb Z^3$ from $0$ to $(n,n,n)$ taking only positive coordinate unit steps. Suppose the laws have uniform exponential intersection tails. For each $n$, use the disordered XY model on the Nishimori line at inverse temperature $\beta>0$, with zero field and free boundary conditions, on any finite $\Lambda\subset\mathbb Z^3$ containing $\{0,\ldots,n\}^3$. Let $\mathbb E^{XY}_\beta$ denote expectation over the edge disorder, and set $\lambda_\beta=\mathbb E^{XY}_\beta[e^{\mathrm i\omega_{u,v}}]$ for any oriented nearest-neighbor edge $(u,v)$ in the box, with $\mathrm i^2=-1$. When $\lambda_\beta\ne0$, set

$$
R_{\beta,\mu_n}(\omega)=\lambda_\beta^{-3n}\,\mathbb E_{p\sim\mu_n}\!\left[\prod_{(u,v)\in p} e^{\mathrm i\omega_{u,v}}\right],
$$

where the product uses each of the $3n$ steps in its traversal direction and the path average is taken at fixed $\omega$. There exist $\beta_0>1$ and $a>0$, depending only on the uniform intersection-tail constants, such that for every $\beta\ge\beta_0$ one has $\lambda_\beta\ne0$ and, for every $n\ge1$,

$$
\mathbb E^{XY}_\beta\bigl[|R_{\beta,\mu_n}(\omega)|^2\bigr]\le 1+\frac{a\log\beta}{\beta},
$$

where $\log$ is the natural logarithm.

## Depends on

- [The disordered XY model on the Nishimori line](disordered-xy-model-on-the-nishimori-line.md)
- [Exponential intersection tails for lattice paths](exponential-path-intersection-tails.md)

## Proof depends on

None.

## Sources

- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", Journal of Mathematical Physics 63(9) (2022), 093302, doi:10.1063/5.0087024, arXiv:2109.01617v3, §2, equations (2.6), (2.7), and (2.10) and Lemma 2.5, p. 11, and proof of Lemma 2.5, p. 13.
