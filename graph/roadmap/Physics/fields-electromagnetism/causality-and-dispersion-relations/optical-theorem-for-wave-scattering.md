# Optical theorem for time-harmonic wave scattering

For time-harmonic scattering of a unit plane wave ($k > 0$) by a localized obstacle with far-field scattering amplitude $f(\hat{\mathbf{n}}, \hat{\mathbf{n}}_0)$, energy conservation equates the total extinction cross section to $(4\pi/k)\operatorname{Im} f(\hat{\mathbf{n}}_0, \hat{\mathbf{n}}_0)$.

**Theorem (Optical theorem).** Let $k > 0$, $\hat{\mathbf{n}}_0 \in S^2$, and consider a localized scatterer supported inside a bounded region $B_R(0) \subset \mathbb{R}^3$. Suppose a time-harmonic total scalar wave field $u = u_{\mathrm{inc}} + u_{\mathrm{sca}}$ solving $(\Delta + k^2)u = 0$ outside $B_R(0)$ consists of the incident plane wave $u_{\mathrm{inc}} = e^{ik\hat{\mathbf{n}}_0\cdot\mathbf{x}}$ plus an outgoing scattered field obeying the uniform far-field asymptotic expansion

$$
u_{\mathrm{sca}}(r\hat{\mathbf{n}}) = f(\hat{\mathbf{n}}, \hat{\mathbf{n}}_0)\,\frac{e^{ikr}}{r} + O(r^{-2}), \qquad \frac{\partial u_{\mathrm{sca}}}{\partial r}(r\hat{\mathbf{n}}) = ik f(\hat{\mathbf{n}}, \hat{\mathbf{n}}_0)\,\frac{e^{ikr}}{r} + O(r^{-2})
$$

as $r = |\mathbf{x}| \to \infty$, with $f(\cdot, \hat{\mathbf{n}}_0) \in C^2(S^2;\mathbb{C})$. Define the **scattering**, **absorption**, and **total extinction cross sections** by $\sigma_{\mathrm{ext}} = \sigma_{\mathrm{sca}} + \sigma_{\mathrm{abs}}$ where

$$
\sigma_{\mathrm{sca}} = \int_{S^2} |f(\hat{\mathbf{n}}, \hat{\mathbf{n}}_0)|^2\,d\Omega, \qquad \sigma_{\mathrm{abs}} = -\frac{1}{k}\lim_{r\to\infty}\operatorname{Im}\iint_{|\mathbf{x}|=r} \overline{u}\,\frac{\partial u}{\partial r}\,dS.
$$

Then

$$
\sigma_{\mathrm{ext}} = \frac{4\pi}{k}\operatorname{Im} f(\hat{\mathbf{n}}_0, \hat{\mathbf{n}}_0).
$$

For electromagnetic waves with incident polarization $\hat{\boldsymbol{\epsilon}}_0$ and vector amplitude $\mathbf{f}$, the identical Poynting flux balance yields

$$
\sigma_{\mathrm{ext}} = \frac{4\pi}{k}\operatorname{Im}\!\big(\overline{\hat{\boldsymbol{\epsilon}}_0}\cdot\mathbf{f}(\hat{\mathbf{n}}_0, \hat{\mathbf{n}}_0)\big).
$$

## Context

Fundamental interference identity across optics, acoustics, and quantum scattering: power removed from the incident beam by scattering and absorption equals the destructive interference between incident and forward-scattered waves.

## Depends on

- [Poynting's theorem](../electrodynamics/poynting-theorem.md)

## Proof depends on

- [Poynting's theorem](../electrodynamics/poynting-theorem.md)

## Expansion

Expand the total outward flux $\operatorname{Im}\iint_{S_r} \overline{u}\,\partial_r u\,dS$ on $|\mathbf{x}| = r$ with $u = u_{\mathrm{inc}} + u_{\mathrm{sca}}$: the incident-incident flux vanishes, the scattered-scattered flux converges to $k\sigma_{\mathrm{sca}}$, and the cross terms reduce to an oscillatory integral over $\hat{\mathbf{n}} \in S^2$ with phase $e^{ikr(1 - \hat{\mathbf{n}}_0\cdot\hat{\mathbf{n}})}$ (stationary at $\hat{\mathbf{n}} = \pm\hat{\mathbf{n}}_0$). Applying stationary phase (or integrating by parts in $\mu = \hat{\mathbf{n}}_0\cdot\hat{\mathbf{n}} \in [-1, 1]$) cancels the backward pole $\mu = -1$ and evaluates the forward pole $\mu = +1$ to $-4\pi\operatorname{Im} f(\hat{\mathbf{n}}_0, \hat{\mathbf{n}}_0)$.

## Sources

- J. D. Jackson, *Classical Electrodynamics*, 3rd ed. (Wiley, 1999), Section 10.11, Eqs. (10.135)–(10.139), pp. 500–502.
- M. Born and E. Wolf, *Principles of Optics*, 7th ed. (Cambridge University Press, 1999), Section 13.3 (scalar theorem) and Section 13.6.3 (electromagnetic waves), [doi.org](https://doi.org/10.1017/CBO9781139644181).
- C. F. Bohren and D. R. Huffman, *Absorption and Scattering of Light by Small Particles* (Wiley, 1983), Section 3.4, [doi.org](https://doi.org/10.1002/9783527618156).
