# Classical semicircle eigenvalue locations

For an integer $N \ge 1$, the classical eigenvalue locations $\gamma_1 < \gamma_2 < \dots < \gamma_N$ in $(-2, 2)$ are defined as the midpoint quantiles of the Wigner semicircle density $\rho_{\mathrm{sc}}(x) = \frac{1}{2\pi}\sqrt{(4 - x^2)_+}$.

Fix an integer $N \ge 1$ and let $\rho_{\mathrm{sc}}(x) = \frac{1}{2\pi}\sqrt{(4 - x^2)_+}$ be the semicircle probability density supported on $[-2, 2]$. Because the cumulative distribution function $F_{\mathrm{sc}}(t) := \int_{-2}^t \rho_{\mathrm{sc}}(x)\, dx$ is strictly increasing and continuous from $[-2, 2]$ onto $[0, 1]$, each $k \in \{1, \dots, N\}$ determines a unique **classical eigenvalue location** (or **classical quantile**) $\gamma_k = \gamma_{k,N} \in (-2, 2)$ by

$$
\int_{-2}^{\gamma_k} \rho_{\mathrm{sc}}(x)\, dx = \frac{k - \tfrac{1}{2}}{N}, \qquad 1 \le k \le N.
$$

This midpoint convention is Bourgade–Lopatto–Zeitouni, equation (1.6). Erdős–Knowles–Yau–Yin (Section 7, equation (7.26)) and Erdős–Yau–Yin (Section 1, equation (1.3)) use $k/N$ in place of $(k - \tfrac{1}{2})/N$.

*Formalization note.* The Lean gives points $\gamma_k$ in $(-2, 2)$ with these quantile masses but does not state that they are unique or increasing, or that $F_{\mathrm{sc}}$ is strictly increasing and continuous.

## Expansion

Statement prerequisites:

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Semicircle density](../semicircle-pdfreal.md)

Proof prerequisites:

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), no. 1, 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Section 1.2, equation (1.6) (midpoint convention $(k - 1/2)/N$).
- L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, [DOI](https://doi.org/10.1214/EJP.v18-2473), Section 7, equation (7.26) (variant with $k/N$).
- L. Erdős, H.-T. Yau, and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*, Adv. Math. 229 (2012), no. 3, 1435–1515, [DOI](https://doi.org/10.1016/j.aim.2011.12.010), Section 1, equation (1.3) (variant with $k/N$).
