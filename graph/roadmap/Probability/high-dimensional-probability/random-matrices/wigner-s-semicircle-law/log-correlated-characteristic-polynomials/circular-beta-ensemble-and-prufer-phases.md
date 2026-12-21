# Circular beta-ensemble, CMV matrices, and Prüfer phases

The circular $\beta$-ensemble ($\mathrm{C}\beta\mathrm{E}_N$) is the $N$-particle log-gas on the unit circle with Vandermonde weight $\prod_{j < k} |e^{i\theta_j} - e^{i\theta_k}|^\beta$, realized by the Killip–Nenciu sparse unitary CMV matrix whose Verblunsky coefficients generate the multi-scale Prüfer phase martingale for the characteristic polynomial.

Fix an integer $N \ge 1$ and inverse temperature $\beta > 0$.

1. **Circular $\beta$-ensemble ($\mathrm{C}\beta\mathrm{E}_N$):** The probability measure on $[0, 2\pi)^N$ with joint eigenangle density

    $$
    p_{N,\beta}^{\mathrm{circ}}(\theta_1, \dots, \theta_N) := \frac{1}{Z_{N,\beta}^{\mathrm{circ}}} \prod_{1 \le j < k \le N} \bigl|e^{i\theta_j} - e^{i\theta_k}\bigr|^\beta, \qquad Z_{N,\beta}^{\mathrm{circ}} = (2\pi)^N \frac{\Gamma(1 + \beta N / 2)}{\Gamma(1 + \beta / 2)^N},
    $$

    specializing to Haar measure on $U(N)$ (CUE) when $\beta = 2$.

2. **Killip–Nenciu CMV matrix and Verblunsky coefficients:** Let $\alpha_0, \dots, \alpha_{N-2}$ be independent rotationally invariant complex random variables in the open unit disk $\mathbb{D}$ such that $|\alpha_k|^2 \sim \operatorname{Beta}(1, \frac{\beta}{2}(k + 1))$ (for $0 \le k \le N - 2$), and let $\alpha_{N-1}$ be uniform on $S^1$, independent of the rest. The unitary five-diagonal Cantero–Moral–Velázquez (CMV) matrix $\mathcal{C}_N$ built from $(\alpha_0, \dots, \alpha_{N-1})$ has eigenvalues distributed according to $\mathrm{C}\beta\mathrm{E}_N$.

3. **Prüfer phases:** Define the monic orthogonal polynomials $\Phi_k(z)$ recursively by the Szegő recurrence $\Phi_{k+1}(z) = z \Phi_k(z) - \overline{\alpha_k}\, \Phi_k^*(z)$ ($\Phi_0 = 1$, $\Phi_k^*(z) = z^k \overline{\Phi_k(1/\bar z)}$). Setting $e^{i\Psi_k(\theta)} := e^{i\theta} \Phi_k(e^{i\theta}) / \Phi_k^*(e^{i\theta})$ defines the **Prüfer phase** $\Psi_k(\theta)$, which expresses the log-characteristic polynomial as the telescoping martingale sum

    $$
    \log \Phi_N^*(e^{i\theta}) = \sum_{k=0}^{N-1} \log\bigl(1 - \alpha_k e^{i\Psi_k(\theta)}\bigr),
    $$

    providing an exact scale-by-scale (logarithmic in $k$) decomposition of the log-characteristic polynomial analogous to a branching random walk.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Proof depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Sources

- R. Killip and I. Nenciu, *Matrix models for circular ensembles*, Int. Math. Res. Not. IMRN 2004 (2004), no. 50, 2665–2701, [DOI](https://doi.org/10.1155/S1073792804141597), Section 4, Theorem 1 and Proposition B.2 (reversed Verblunsky indexing).
- R. Chhaibi, T. Madaule, and J. Najnudel, *On the maximum of the $\mathrm{C}\beta\mathrm{E}$ field*, Duke Math. J. 167 (2018), no. 12, 2243–2345, [DOI](https://doi.org/10.1215/00127094-2018-0016), Section 2.1, equation (2.2).
- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm{C}\beta\mathrm{E}$ ensemble*, Forum Math. Sigma 13 (2025), e1, 1–126, [DOI](https://doi.org/10.1017/fms.2024.129), Section 1.2 and Section 2.
