# Signal cancellation of perfectly correlated sources in LCMV beamforming

When two distinct cortical sources with linearly independent lead fields are perfectly correlated, the scalar LCMV beamformer exploits the second source to cancel the first, driving the reconstructed target signal to zero in the low-noise limit.

**Theorem (Van Veen et al. 1997; Sekihara et al. 2002).** Let $l_1, l_2 \in \mathbb{R}^m$ ($m \ge 2$) be linearly independent lead-field vectors for two scalar sources $q_1, q_2$ that are perfectly correlated: $q_2 = \alpha\,q_1$ for some nonzero $\alpha \in \mathbb{R} \setminus \{0\}$, with $\operatorname{Var}(q_1) = \sigma_s^2 > 0$. Under additive isotropic sensor noise $\varepsilon \sim (0, \sigma_n^2 I_m)$ ($\sigma_n^2 > 0$) independent of $q_1$, the observed vector is $y = v\,q_1 + \varepsilon$ where $v = l_1 + \alpha l_2 \ne 0$, with sensor covariance $C_y = \sigma_s^2 v v^{\mathsf{T}} + \sigma_n^2 I_m \succ 0$. Let $w_1^* = (C_y^{-1} l_1) / (l_1^{\mathsf{T}} C_y^{-1} l_1)$ be the LCMV beamformer steered to $l_1$. Then:

$$
(w_1^*)^{\mathsf{T}} v = \frac{\sigma_n^2\,(l_1^{\mathsf{T}} v)}{\sigma_n^2\,\|l_1\|_2^2 + \sigma_s^2\,\bigl(\|l_1\|_2^2\|v\|_2^2 - (l_1^{\mathsf{T}} v)^2\bigr)}.
$$

Because $l_1$ and $l_2$ are linearly independent and $\alpha \ne 0$, $\|l_1\|_2^2\|v\|_2^2 - (l_1^{\mathsf{T}} v)^2 > 0$ strictly; consequently, as $\sigma_n^2 \downarrow 0$,

$$
(w_1^*)^{\mathsf{T}} v = O(\sigma_n^2) \longrightarrow 0, \qquad \operatorname{Var}\bigl((w_1^*)^{\mathsf{T}} (v q_1)\bigr) = \sigma_s^2\,\bigl((w_1^*)^{\mathsf{T}} v\bigr)^2 \longrightarrow 0,
$$

exhibiting complete signal cancellation despite satisfying $(w_1^*)^{\mathsf{T}} l_1 = 1$.

**Proof sketch.** Applying the Sherman–Morrison formula to $C_y = \sigma_n^2 I_m + \sigma_s^2 v v^{\mathsf{T}}$ yields

$$
C_y^{-1} = \frac{1}{\sigma_n^2}\left(I_m - \frac{\sigma_s^2}{\sigma_n^2 + \sigma_s^2 \|v\|_2^2}\,v v^{\mathsf{T}}\right).
$$

Computing $v^{\mathsf{T}} C_y^{-1} l_1 = (l_1^{\mathsf{T}} v) / (\sigma_n^2 + \sigma_s^2\|v\|_2^2)$ and $l_1^{\mathsf{T}} C_y^{-1} l_1 = \frac{\sigma_n^2\|l_1\|_2^2 + \sigma_s^2(\|l_1\|_2^2\|v\|_2^2 - (l_1^{\mathsf{T}} v)^2)}{\sigma_n^2(\sigma_n^2 + \sigma_s^2\|v\|_2^2)}$ and dividing gives the exact formula; strict Cauchy–Schwarz inequality for linearly independent $l_1, v$ makes the $\sigma_s^2$ denominator term strictly positive.

## Depends on

- [Closed-form LCMV beamformer weights and spatial output variance](lcmv-closed-form-filter-and-output-power.md)

## Proof depends on

- [Closed-form LCMV beamformer weights and spatial output variance](lcmv-closed-form-filter-and-output-power.md)

## Sources

- B. D. Van Veen, W. van Drongelen, M. Yuchtman and A. Suzuki, "Localization of brain electrical activity via linearly constrained minimum variance spatial filtering", *IEEE Transactions on Biomedical Engineering* 44(9) (1997), 867–880, Section II.C, [doi:10.1109/10.623056](https://doi.org/10.1109/10.623056).
- K. Sekihara, S. S. Nagarajan, D. Poeppel and A. Marantz, "Performance of an MEG adaptive-beamformer technique in the presence of correlated neural activities: effects on signal intensity and time-course estimates", *IEEE Transactions on Biomedical Engineering* 49(12) (2002), 1534–1546, [doi:10.1109/TBME.2002.805485](https://doi.org/10.1109/TBME.2002.805485).
