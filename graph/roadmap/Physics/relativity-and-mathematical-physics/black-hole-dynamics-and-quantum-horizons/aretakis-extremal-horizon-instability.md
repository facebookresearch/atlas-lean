# Aretakis instability of extremal black hole horizons

On extremal black holes the event horizon has zero surface gravity and no red-shift; as a result, linear waves on extreme Reissner–Nordström obey conservation laws along the horizon, and when a conserved charge is nonzero, the matching transversal derivative fails to decay and higher transversal derivatives blow up at late times.

Setting: signature $(-,+,+,+)$, units $G=c=1$. Extreme Reissner–Nordström spacetime of mass $M>0$ and charge $|Q|=M$ is covered, near and beyond its event horizon, by ingoing Eddington–Finkelstein coordinates $(v,r,\theta,\phi)$ in which

$$
g=-D(r)\,dv^2+2\,dv\,dr+r^2\left(d\theta^2+\sin^2\theta\,d\phi^2\right),\qquad D(r)=\left(1-\frac{M}{r}\right)^2,
$$

and the future event horizon is $\mathcal{H}^+=\{r=M\}$, where $D$ vanishes to second order. Let $\Sigma_0$ be a spacelike hypersurface crossing $\mathcal{H}^+$ and terminating at null infinity or asymptotically flat, and let $\psi$ be a smooth solution of the wave equation $\Box_g\psi=0$ in the future domain of dependence of $\Sigma_0$, with suitably decaying data on $\Sigma_0$. Write $\psi_\ell$ for the projection of $\psi$ onto spherical harmonics of degree $\ell$.

**Theorem (Aretakis 2011).** (i) $\psi$ and its derivatives tangential to $\mathcal{H}^+$ decay along $\mathcal{H}^+$ as $v\to\infty$. (ii) For each $\ell\ge 0$ there are constants $\beta_{\ell,i}$, $0\le i\le\ell$, depending only on $M$ and $\ell$, such that

$$
H_\ell[\psi]=\left(\partial_r^{\ell+1}\psi_\ell+\sum_{i=0}^{\ell}\beta_{\ell,i}\,\partial_r^{i}\psi_\ell\right)\Big|_{r=M}
$$

is independent of $v$ along $\mathcal{H}^+$; for $\ell=0$, $H_0[\psi]=\left(\partial_r\psi_0+\frac{1}{M}\psi_0\right)\big|_{r=M}$. (iii) If the function $H_\ell[\psi]$ of the angles is not identically zero, which holds for generic data, then on $\mathcal{H}^+$ the $L^2(S^2)$ norm of $\partial_r^{\ell+1}\psi_\ell$ does not decay, and the $L^2(S^2)$ norm of $\partial_r^{k}\psi_\ell$ tends to $\infty$ as $v\to\infty$ for every $k\ge\ell+2$. The same holds for the absolute values along every generator of $\mathcal{H}^+$ on which $H_\ell[\psi]\neq 0$; on the other generators these derivatives need not grow. Under hypotheses of their own, analogous conservation laws and horizon instabilities hold for axisymmetric waves on extreme Kerr and on further extremal horizons (Aretakis 2012, 2015).

## Depends on

- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Kerr horizons and extremality](../../physical-cosmology/rotating-black-holes/kerr-horizons-and-extremality.md)

## Proof depends on

- [Linear wave decay on Schwarzschild and Kerr](../positive-mass-and-black-hole-stability/linear-wave-decay-on-schwarzschild-and-kerr.md)

## Expansion

(1) Write the wave operator in ingoing Eddington–Finkelstein coordinates and decompose into spherical harmonics; (2) evaluate the equation on $r=M$, where $D$ and $D'$ vanish, to obtain $\partial_v\left(\partial_r\psi_0+\frac{1}{M}\psi_0\right)=0$ for $\ell=0$, and derive the higher conservation laws by commuting with $\partial_r^{\ell}$; (3) prove energy boundedness and integrated local energy decay with degenerate weights at the horizon, using vector fields adapted to the absence of red-shift; (4) prove pointwise decay of $\psi$ and its tangential derivatives along $\mathcal{H}^+$; (5) combine decay of the lower-order terms with conservation of $H_\ell$ to obtain non-decay of $\partial_r^{\ell+1}\psi_\ell$ where $H_\ell\neq 0$; (6) differentiate the equation once more in $r$ to show that $\partial_r^{\ell+2}\psi_\ell$ grows at least linearly in $v$ there, and inductively for higher derivatives; (7) show that $H_\ell$ is not identically zero for generic data.

## Sources

- S. Aretakis, Stability and instability of extreme Reissner–Nordström black hole spacetimes for linear scalar perturbations I, Communications in Mathematical Physics 307 (2011), 17–63.
- S. Aretakis, Stability and instability of extreme Reissner–Nordström black hole spacetimes for linear scalar perturbations II, Annales Henri Poincaré 12 (2011), 1491–1538, doi:10.1007/s00023-011-0110-7.
- S. Aretakis, Decay of axisymmetric solutions of the wave equation on extreme Kerr backgrounds, Journal of Functional Analysis 263 (2012), 2770–2831.
- S. Aretakis, Horizon instability of extremal black holes, Advances in Theoretical and Mathematical Physics 19 (2015), 507–530.
