# Luminosity distance in a flat dust universe

In the expanding, spatially flat FLRW solution with pressureless matter alone and zero cosmological constant, the bolometric luminosity distance is not linear in redshift, even though its tangent at the origin is the linear Hubble law.

Normalize the scale factor by $a(t_0)=1$, let $H_0=H(t_0)>0$ and $c>0$, and take the source and observer to be comoving. Assume isotropic emission, transparent propagation and photon conservation. For $z>0$ define $d_L$ by $F=L/(4\pi d_L^2)$, where $L>0$ is the rest-frame bolometric luminosity and $F$ is the received bolometric flux. Extend $d_L$ continuously to $z=0$. Then for $z\ge 0$,

$$
d_L(z)=\frac{2c}{H_0}\left[(1+z)-\sqrt{1+z}\right],\qquad d_L'(0^+)=\frac{c}{H_0}.
$$

## Worked derivation

Start from $H(z)=H_0(1+z)^{3/2}$. The dust mass density scales as $a^{-3}$, the flat Friedmann equation with $\Lambda=0$ gives $H^2\propto a^{-3}$, and expansion selects the positive root. The radial comoving distance is therefore

$$
D_C(z)=\frac{c}{H_0}\int_0^z(1+u)^{-3/2}\,du
      =\frac{2c}{H_0}\left(1-\frac{1}{\sqrt{1+z}}\right).
$$

In flat space the present sphere over which the light spreads has area $4\pi D_C^2$. Each received photon has $1/(1+z)$ of its emitted energy, and photons arrive at $1/(1+z)$ of the emission rate. Thus $d_L=(1+z)D_C$, which gives the stated result. The flat-space step matters: with spatial curvature one uses the transverse comoving distance, not $D_C$, in this last relation.

For the tangent, rationalize the difference before dividing by $z$:

$$
\frac{d_L(z)}{z}=\frac{2c}{H_0}\frac{\sqrt{1+z}}{1+\sqrt{1+z}}
\longrightarrow \frac{c}{H_0}\quad (z\to0^+).
$$

At $z=3$, $D_C=c/H_0$ and $d_L=4c/H_0$; the linear approximation gives $3c/H_0$, 25% below the exact luminosity distance. This is a prediction for a specified background, not an estimate of the matter content of our universe. For an independent near-origin check, the [second-order luminosity-distance law](../../astrophysics/radiation-and-observation/luminosity-distance-to-second-order-in-redshift.md) gives a $z^2$ coefficient of $1/4$ in $H_0d_L/c$ when the dust deceleration parameter is $q_0=1/2$.

## Depends on

- [Newtonian derivation of the Friedmann equation](newtonian-derivation-of-the-friedmann-equation.md): the homogeneous dust expansion law, not the geometry of light propagation.
- [Lookback time and comoving distance as redshift integrals](lookback-time-comoving-distance.md): the radial distance convention.

## Proof depends on

- [Newtonian derivation of the Friedmann equation](newtonian-derivation-of-the-friedmann-equation.md): the flat expanding dust branch.
- [Lookback time and comoving distance as redshift integrals](lookback-time-comoving-distance.md): the integral evaluated above.

## Sources

- V. Sahni and A. Starobinsky, *The Case for a Positive Cosmological Λ-term*, Int. J. Mod. Phys. D 9 (2000), no. 4, 373–443, read through the NED copy of the published paper: [§4.2, Eqs. (22)–(30)](https://ned.ipac.caltech.edu/level5/March02/Sahni/Sahni4_2.html): flux convention, radial integral and exact flat matter-dominated result (30).
- D. W. Hogg, *Distance measures in cosmology*, [§5, Eq. (15)](https://ned.ipac.caltech.edu/level5/Hogg/Hogg5.html) and [§7, Eqs. (19)–(20)](https://ned.ipac.caltech.edu/level5/Hogg/Hogg7.html): transverse distance and bolometric luminosity distance.
- D. Tong, *Cosmology*, [§1.3.1, simple solutions](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS3.SSS1): the flat dust scale factor; [§1.1.5, measuring distance](https://www.damtp.cam.ac.uk/user/tong/cosmo/cosmohtml/S1.html#SS1.SSS5): the expansion $d_L=(c/H_0)\left(z+\tfrac12(1-q_0)z^2+\cdots\right)$, whose linear term gives $d_L'(0^+)=c/H_0$.
