# Discrete EEG/MEG lead-field gain matrix and linear observation model

Discretizing the cortical source space onto $p$ fixed- or free-orientation dipole sites collapses the linear quasistatic Maxwell forward problem into an $m \times p$ lead-field gain matrix $L$ mapping source amplitudes to $m$ sensor readings.

**Definition.** Fix a volume-conductor forward model with $m \ge 1$ sensor channels (EEG electrodes relative to a fixed reference, or MEG magnetometers and gradiometers) and $N_s \ge 1$ discrete source locations $r_1, \dots, r_{N_s} \in \Omega$. For fixed cortical-normal orientations ($k = 1$, $p = N_s$) or free 3D dipole orientations ($k = 3$, $p = 3 N_s$), the **lead-field (gain) matrix** $L = [L_1, \dots, L_{N_s}] \in \mathbb{R}^{m \times p}$ (with block $L_i \in \mathbb{R}^{m \times k}$ at site $r_i$) is defined column-wise by evaluating the linear forward sensor functionals on unit basis dipoles at each site $r_i$. The **discrete linear EEG/MEG observation model** at one time sample is

$$
y = L q + \varepsilon,
$$

where $q \in \mathbb{R}^p$ stacks the dipole amplitudes, $y \in \mathbb{R}^m$ is the sensor vector, and $\varepsilon \in \mathbb{R}^m$ is zero-mean additive sensor noise with symmetric positive-definite covariance $C_\varepsilon \succ 0$. In distributed cortical imaging, typically $p \gg m$, so $\ker L \ne \{0\}$ and the noiseless problem admits an affine subspace of compatible sources.

## Depends on

- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md)
- [Geselowitz boundary integral equation for the EEG potential](geselowitz-electric-boundary-integral-equation.md)
- [Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor](geselowitz-magnetic-field-formula.md)
- [Sarvas closed-form MEG formula for a spherically symmetric head](sarvas-spherical-head-meg-formula.md)
- [Source ambiguity in an EEG or MEG lead field](../../../Biology/mathematical-neuroscience/part-02/part-04/brain-and-cognitive-science/neural-measurement/eeg-meg-lead-field.md)

## Proof depends on

- [Existence and uniqueness of the quasistatic EEG potential up to reference](eeg-poisson-uniqueness-up-to-reference.md)
- [Geselowitz boundary integral equation for the EEG potential](geselowitz-electric-boundary-integral-equation.md)
- [Geselowitz formula for the magnetic field outside a piecewise-homogeneous conductor](geselowitz-magnetic-field-formula.md)
- [Sarvas closed-form MEG formula for a spherically symmetric head](sarvas-spherical-head-meg-formula.md)
- [Source ambiguity in an EEG or MEG lead field](../../../Biology/mathematical-neuroscience/part-02/part-04/brain-and-cognitive-science/neural-measurement/eeg-meg-lead-field.md)

## Sources

- S. Baillet, J. C. Mosher and R. M. Leahy, "Electromagnetic brain mapping", *IEEE Signal Processing Magazine* 18(6) (2001), 14–30, Section II, [doi:10.1109/79.962275](https://doi.org/10.1109/79.962275).
- M. Hämäläinen et al., "Magnetoencephalography — theory, instrumentation, and applications", *Reviews of Modern Physics* 65(2) (1993), 413–497, Section V.B, [doi:10.1103/RevModPhys.65.413](https://doi.org/10.1103/RevModPhys.65.413).
