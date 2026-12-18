# Geweke frequency-domain (spectral) Granger causality

Geweke's spectral Granger causality resolves directional causal influence at each frequency $\omega$ by orthogonalizing the innovations and comparing the total auto-spectrum of the target block against its intrinsic-innovation spectrum.

**Definition (Geweke 1982).** Let $Z_t = (X_t^{\mathsf{T}}, Y_t^{\mathsf{T}})^{\mathsf{T}}$ ($X_t \in \mathbb{R}^{d_1}$, $Y_t \in \mathbb{R}^{d_2}$) be a stable causal $\mathrm{MVAR}(p)$ process with block-partitioned transfer matrix $H(\omega) = \begin{pmatrix} H_{11}(\omega) & H_{12}(\omega) \\ H_{21}(\omega) & H_{22}(\omega) \end{pmatrix}$ and innovation covariance $\Sigma = \begin{pmatrix} \Sigma_{11} & \Sigma_{12} \\ \Sigma_{21} & \Sigma_{22} \end{pmatrix} \succ 0$. Apply the block-lower-triangular orthogonalization matrix

$$
P = \begin{pmatrix} I_{d_1} & 0 \\ -\Sigma_{21}\Sigma_{11}^{-1} & I_{d_2} \end{pmatrix}, \qquad P^{-1} = \begin{pmatrix} I_{d_1} & 0 \\ \Sigma_{21}\Sigma_{11}^{-1} & I_{d_2} \end{pmatrix},
$$

yielding uncorrelated transformed innovations with covariance $\widetilde{\Sigma} = P \Sigma P^{\mathsf{T}} = \operatorname{diag}(\Sigma_{11}, \Sigma_{22|1})$ (where $\Sigma_{22|1} = \Sigma_{22} - \Sigma_{21}\Sigma_{11}^{-1}\Sigma_{12} \succ 0$) and transformed transfer matrix $\widetilde{H}(\omega) = H(\omega) P^{-1}$ with top-left block $\widetilde{H}_{11}(\omega) = H_{11}(\omega) + H_{12}(\omega)\Sigma_{21}\Sigma_{11}^{-1}$ and top-right block $\widetilde{H}_{12}(\omega) = H_{12}(\omega)$. The target auto-spectrum splits into intrinsic and causal components:

$$
S_{XX}(\omega) = \widetilde{H}_{11}(\omega)\,\Sigma_{11}\,\widetilde{H}_{11}(\omega)^H + H_{12}(\omega)\,\Sigma_{22|1}\,H_{12}(\omega)^H.
$$

At every frequency $\omega \in [-\pi, \pi]$ where $\widetilde{H}_{11}(\omega)$ is invertible, **Geweke's spectral Granger causality** from $Y$ to $X$ is

$$
f_{Y \to X}(\omega) = \log\frac{\det S_{XX}(\omega)}{\det\bigl(\widetilde{H}_{11}(\omega)\,\Sigma_{11}\,\widetilde{H}_{11}(\omega)^H\bigr)}.
$$

In the scalar bivariate case ($d_1 = d_2 = 1$), this simplifies to $f_{Y \to X}(\omega) = \log\bigl(S_{XX}(\omega) / (S_{XX}(\omega) - \Sigma_{22|1}|H_{12}(\omega)|^2)\bigr)$.

## Depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Proof depends on

- [MVAR transfer matrix and spectral density factorization](mvar-transfer-and-spectral-factorization-identity.md)

## Sources

- J. Geweke, "Measurement of linear dependence and feedback between multiple time series", *Journal of the American Statistical Association* 77(378) (1982), 304–313, Section 3, Equations (3.5)–(3.7), [doi:10.1080/01621459.1982.10477803](https://doi.org/10.1080/01621459.1982.10477803).
- M. Ding, Y. Chen and S. L. Bressler, "Granger causality: Basic theory and application to neuroscience", in *Handbook of Time Series Analysis*, Wiley-VCH, 2006, Chapter 17, Equations (17.16)–(17.19), [doi:10.1002/9783527609970.ch17](https://doi.org/10.1002/9783527609970.ch17).
