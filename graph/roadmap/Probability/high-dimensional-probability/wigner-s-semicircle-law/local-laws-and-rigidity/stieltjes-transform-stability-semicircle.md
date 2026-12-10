# Stability of the semicircle self-consistent equation

On the spectral domain $E \in [-10, 10]$, $\eta \in (0, 10]$, the semicircle Stieltjes transform $m_{\mathrm{sc}}(z)$ obeys $|1 - m_{\mathrm{sc}}(z)^2| \asymp \sqrt{\kappa + \eta}$, and the averaged resolvent deviation $[v] = m_N(z) - m_{\mathrm{sc}}(z)$ satisfies the quadratic self-consistent stability bound $(1 - m_{\mathrm{sc}}^2)[v] - m_{\mathrm{sc}}^{-1}[v]^2 = O_\prec(\dots)$.

Let $m_{\mathrm{sc}}(z) = \frac{-z + \sqrt{z^2 - 4}}{2}$ denote the Stieltjes transform of the semicircle law on $\mathbb{C}_+$ (with $\operatorname{Im} m_{\mathrm{sc}}(z) > 0$), satisfying $m_{\mathrm{sc}}(z)^2 + z m_{\mathrm{sc}}(z) + 1 = 0$. For $z = E + i\eta \in \mathbb{C}_+$, set $\kappa := \bigl||E| - 2\bigr|$.

1. **Semicircle stability-factor bounds (Erdős–Knowles–Yau–Yin, Section 4, Lemma 4.3):** There exists a constant $c > 0$ such that for all $E \in [-10, 10]$ and $\eta \in (0, 10]$,

    $$
    c \le |m_{\mathrm{sc}}(z)| \le 1 - c\eta, \qquad \bigl|1 - m_{\mathrm{sc}}(z)^2\bigr| \asymp \sqrt{\kappa + \eta}, \qquad \operatorname{Im} m_{\mathrm{sc}}(z) \asymp \begin{cases} \sqrt{\kappa + \eta} & \text{if } |E| \le 2, \\ \dfrac{\eta}{\sqrt{\kappa + \eta}} & \text{if } |E| \ge 2. \end{cases}
    $$

2. **Averaged self-consistent quadratic stability (Erdős–Knowles–Yau–Yin, Section 6, Lemma 6.6):** For a generalized Wigner matrix with resolvent $G(z) = (H - zI)^{-1}$, let $v_i(z) := G_{ii}(z) - m_{\mathrm{sc}}(z)$, $[v](z) := N^{-1}\sum_{i=1}^N v_i(z) = m_N(z) - m_{\mathrm{sc}}(z)$, $\Theta(z) := |[v](z)|$, and $\Lambda(z) := \max_{i,j} |G_{ij}(z) - \delta_{ij} m_{\mathrm{sc}}(z)|$. For any deterministic control parameter $\Phi$ satisfying $\Theta \prec \Phi$ on the spectral domain $\widetilde{\mathbf{S}}(\gamma) = \{E + i\eta : |E| \le 10,\; \widetilde{\eta}_E \le \eta \le 10\}$ for a fixed $\gamma \in (0, 1/2)$, where $\widetilde{\eta}_E$ is the least $\eta$ such that $\frac{1}{M\eta} \le \min\bigl\{\frac{M^{-\gamma}}{\widetilde{\Gamma}(z)^3},\; \frac{M^{-2\gamma}}{\widetilde{\Gamma}(z)^4 \operatorname{Im} m_{\mathrm{sc}}(z)}\bigr\}$ for all $z = E + i\eta'$ with $\eta \le \eta' \le 10$; here $M := 1/\max_{i,j} s_{ij}$ and $\widetilde{\Gamma}(z)$ is the $\ell^\infty \to \ell^\infty$ norm of $(1 - m_{\mathrm{sc}}(z)^2 S)^{-1}$ on the vectors orthogonal to $(1, \dots, 1)$ (Erdős–Knowles–Yau–Yin, equations (2.11), (2.14), and (2.17)), one has

    $$
    \bigl(1 - m_{\mathrm{sc}}(z)^2\bigr)[v](z) - m_{\mathrm{sc}}(z)^{-1}[v](z)^2 = O_\prec\!\left(\frac{\operatorname{Im} m_{\mathrm{sc}}(z) + \Phi}{N\eta} + \frac{1}{(N\eta)^2} + N^{-\gamma/4} \Phi^2\right).
    $$

## Depends on

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Wigner's semicircle law via the Stieltjes transform and Schur complement](../spectral-laws-and-dyson-bm/semicircle-law-via-stieltjes-transform.md)
- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Wigner's semicircle law via the Stieltjes transform and Schur complement](../spectral-laws-and-dyson-bm/semicircle-law-via-stieltjes-transform.md)
- [Generalized Wigner matrices and stochastic domination](generalized-wigner-matrix-and-stochastic-domination.md)

## Sources

- L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, [DOI](https://doi.org/10.1214/EJP.v18-2473), Section 4, Lemma 4.3, and Section 6, Lemma 6.6.
- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
