# Imaginary part of coherency

Nolte's imaginary part of coherency extracts the imaginary component of normalized complex coherency between two sensors, isolating phase-lagged interactions while suppressing zero-lag instantaneous linear mixing.

**Definition (Nolte et al. 2004).** Let $\{X_t\}_{t \in \mathbb{Z}}$ be a zero-mean weakly stationary multichannel signal with cross-spectral density matrix $S(\omega)$ and complex coherency $C_{ij}(\omega) = S_{ij}(\omega) / \sqrt{S_{ii}(\omega) S_{jj}(\omega)}$ at a frequency $\omega \in [-\pi, \pi]$ where $S_{ii}(\omega) > 0$ and $S_{jj}(\omega) > 0$. The **imaginary part of coherency** between channels $i$ and $j$ is

$$
\operatorname{Im} C_{ij}(\omega) = \frac{\operatorname{Im} S_{ij}(\omega)}{\sqrt{S_{ii}(\omega)\,S_{jj}(\omega)}} \in \mathbb{R}.
$$

Because $S(\omega)$ is Hermitian ($S_{ji}(\omega) = \overline{S_{ij}(\omega)}$), $\operatorname{Im} C_{ii}(\omega) = 0$ and $\operatorname{Im} C_{ji}(\omega) = -\operatorname{Im} C_{ij}(\omega)$ is antisymmetric in $(i, j)$.

## Depends on

- [Multivariate cross-spectral density matrix and complex coherency](multivariate-cross-spectral-density-matrix.md)

## Proof depends on

- [Multivariate cross-spectral density matrix and complex coherency](multivariate-cross-spectral-density-matrix.md)

## Sources

- G. Nolte, O. Bai, L. Wheaton, Z. Mari, S. Vorbach and M. Hallett, "Identifying true brain interaction from EEG data using the imaginary part of coherency", *Clinical Neurophysiology* 115(10) (2004), 2292–2307, Section 2.1, Equations (3)–(5), [doi:10.1016/j.clinph.2004.04.029](https://doi.org/10.1016/j.clinph.2004.04.029).
