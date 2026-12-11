# Da Prato–Debussche decomposition for the 2D dynamic $\Phi^4_2$ equation

The Da Prato–Debussche trick splits the singular 2D $\Phi^4_2$ solution $\phi = Z + v$ into the rough linear stochastic convolution $Z$ plus a function-valued remainder $v$ solving a classical PDE driven by the Wick powers $:Z^n:$.

Consider the regularized two-dimensional dynamic $\Phi^4_2$ stochastic quantization equation on $\mathbb{T}^2$ with counterterm $3 c_\varepsilon \phi_\varepsilon$:

$$
(\partial_t - \Delta + 1)\phi_\varepsilon = -\bigl(\phi_\varepsilon^3 - 3 c_\varepsilon \phi_\varepsilon\bigr) + \xi_\varepsilon = -:\!\phi_\varepsilon^3\!: + \xi_\varepsilon, \qquad \phi_\varepsilon(0) = \phi_0,
$$

where $\xi_\varepsilon = \rho_\varepsilon * \xi$ is spatially mollified space-time white noise and $c_\varepsilon = \mathbb{E}[Z_\varepsilon(t, x)^2] \sim \frac{1}{4\pi}\log \varepsilon^{-1}$ is the variance of the stationary linear solution $(\partial_t - \Delta + 1) Z_\varepsilon = \xi_\varepsilon$. Writing $\phi_\varepsilon = Z_\varepsilon + v_\varepsilon$ and applying the binomial identity for Hermite polynomials $H_3(Z_\varepsilon + v_\varepsilon; c_\varepsilon) = v_\varepsilon^3 + 3 v_\varepsilon^2 Z_\varepsilon + 3 v_\varepsilon :\!Z_\varepsilon^2\!: + :\!Z_\varepsilon^3\!:$, the **Da Prato–Debussche remainder equation** is the random PDE for $v = \phi - Z$:

$$
(\partial_t - \Delta + 1) v = -\Bigl(v^3 + 3 v^2 Z + 3 v :\!Z^2\!: + :\!Z^3\!:\Bigr), \qquad v(0) = \phi_0 - Z(0).
$$

Because each Wick power $:\!Z^k\!: \;\in C([0, T], \mathcal{C}^{-\kappa}(\mathbb{T}^2))$ for arbitrarily small $\kappa > 0$, parabolic Schauder smoothing raises $v$ to spatial regularity $\mathcal{C}^{2 - 2\kappa}(\mathbb{T}^2)$ for $t > 0$, making all products $v^2 Z$ and $v :\!Z^2\!:$ classically well-defined in Besov spaces since $(2 - 2\kappa) + (-\kappa) > 0$.

## Depends on

- [Wick-renormalized powers of the 2D stochastic heat convolution on $\mathbb{T}^2$](wick-renormalized-stochastic-convolution-on-t2.md)

## Proof depends on

- [Wick-renormalized powers of the 2D stochastic heat convolution on $\mathbb{T}^2$](wick-renormalized-stochastic-convolution-on-t2.md)

## Sources

- G. Da Prato and A. Debussche, *Strong solutions to the stochastic quantization equations*, Ann. Probab. 31 (2003), 1900–1916, Section 3, [Project Euclid](https://doi.org/10.1214/aop/1068646370).
- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, Section 1 and Section 4, [Project Euclid](https://doi.org/10.1214/16-AOP1116).
