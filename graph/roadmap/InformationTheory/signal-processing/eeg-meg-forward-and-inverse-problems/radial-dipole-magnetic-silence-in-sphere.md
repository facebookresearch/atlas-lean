# Magnetic silence of radial and center dipoles in a spherical head

Under Sarvas's spherical head model, any current dipole oriented radially or located at the sphere center generates an identically zero exterior magnetic field at every sensor outside the head.

**Theorem.** Under the spherically symmetric volume conductor $\Omega = B_R(0)$ of Sarvas's MEG formula, let $(r_0, q) \in B_R(0) \times \mathbb{R}^3$ be an interior current dipole. If either:

1. $r_0 = 0$ (dipole at the sphere center), or
2. $q = \alpha\,r_0$ for some $\alpha \in \mathbb{R}$ (purely radial dipole),

then $q \times r_0 = 0$, and the exterior magnetic field vanishes identically:

$$
B(r) = 0 \qquad \text{for all } r \in \mathbb{R}^3 \text{ with } \|r\|_2 > R.
$$

Consequently, every exterior MEG sensor in a spherical head responds solely to the tangential component $q_\perp = q - \frac{q \cdot r_0}{\|r_0\|_2^2} r_0$ (for $r_0 \ne 0$), leaving an infinite-dimensional subspace of radial neural currents magnetically silent.

**Proof sketch.** In both cases $q \times r_0 = 0$. Substituting $q \times r_0 = 0$ directly into Sarvas's formula (whose denominator $F(r, r_0)^2$ is strictly positive for all $\|r_0\|_2 < R < \|r\|_2$) yields $B(r) = 0$ identically.

## Depends on

- [Sarvas closed-form MEG formula for a spherically symmetric head](sarvas-spherical-head-meg-formula.md)

## Proof depends on

- [Sarvas closed-form MEG formula for a spherically symmetric head](sarvas-spherical-head-meg-formula.md)

## Sources

- J. Sarvas, "Basic mathematical and electromagnetic concepts of the biomagnetic inverse problem", *Physics in Medicine and Biology* 32(1) (1987), 11–22, Section 4, [doi:10.1088/0031-9155/32/1/004](https://doi.org/10.1088/0031-9155/32/1/004).
- G. Dassios and A. S. Fokas, *Electroencephalography and Magnetoencephalography*, de Gruyter, 2020, Section 4.2, [doi:10.1515/9783110547535](https://doi.org/10.1515/9783110547535).
