# Linearly constrained minimum-variance (LCMV) spatial beamformer

The linearly constrained minimum-variance (LCMV) beamformer constructs an adaptive spatial filter at a target brain location by minimizing total filtered sensor output variance subject to a unit-gain constraint on the target lead field.

**Definition (Van Veen et al. 1997).** Let $C_y \in \mathbb{R}^{m \times m}$ be a symmetric positive-definite sensor data covariance matrix ($C_y \succ 0$) and let $L_r \in \mathbb{R}^{m \times k}$ ($1 \le k \le m$; $k = 1$ for fixed orientation, $k = 3$ for free orientation) be a full-column-rank lead-field matrix for target location $r \in \Omega$. The **LCMV spatial beamformer** at location $r$ is the solution $W_r \in \mathbb{R}^{m \times k}$ to the linearly constrained quadratic program

$$
\min_{W \in \mathbb{R}^{m \times k}} \operatorname{tr}\bigl(W^{\mathsf{T}} C_y W\bigr) \qquad \text{subject to} \qquad W^{\mathsf{T}} L_r = I_k.
$$

The unit-gain constraint $W^{\mathsf{T}} L_r = I_k$ passes activity originating at $r$ with zero distortion, while minimizing $\operatorname{tr}(W^{\mathsf{T}} C_y W)$ adaptively attenuates interfering sources and noise from other locations.

## Depends on

- [Discrete EEG/MEG lead-field gain matrix and linear observation model](discrete-lead-field-operator-and-gain-matrix.md)

## Proof depends on

- [Discrete EEG/MEG lead-field gain matrix and linear observation model](discrete-lead-field-operator-and-gain-matrix.md)

## Sources

- B. D. Van Veen, W. van Drongelen, M. Yuchtman and A. Suzuki, "Localization of brain electrical activity via linearly constrained minimum variance spatial filtering", *IEEE Transactions on Biomedical Engineering* 44(9) (1997), 867–880, Section II.B, [doi:10.1109/10.623056](https://doi.org/10.1109/10.623056).
- K. Sekihara and S. S. Nagarajan, *Adaptive Spatial Filters for Electromagnetic Brain Imaging*, Springer, 2008, Section 4.2, [doi:10.1007/978-3-540-79370-0](https://doi.org/10.1007/978-3-540-79370-0).
