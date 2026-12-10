# Local well-posedness of the 2D $\Phi^4_2$ equation via Da Prato–Debussche

Given the enhanced Gaussian data $(Z, :Z^2:, :Z^3:)$, the Da Prato–Debussche remainder equation for 2D $\Phi^4_2$ admits a unique maximal mild solution $v$ on $[0, T^*)$ whose solution map is locally Lipschitz on every $[0, T]$ with $T < T^*$.

Fix $0 < \kappa < \frac{1}{6}$, let $\eta \in [\kappa, \frac{2}{3} - 2\kappa)$ and $\beta \in (2\kappa, \frac{2}{3} - \eta)$ (so that $3(\beta + \eta)/2 < 1$ and the cubic Duhamel weight $s^{-3(\beta+\eta)/2}$ is integrable at $s = 0$), and let $\mathbb{Z} = (Z, :\!Z^2\!:, :\!Z^3\!:) \in C([0, T_0], \mathcal{C}^{-\kappa}(\mathbb{T}^2))^3$ be the canonical Wick-renormalized linear stochastic convolution on $\mathbb{T}^2$. Given an initial distribution $\phi_0 \in \mathcal{C}^{-\eta}(\mathbb{T}^2)$, set $v_0 := \phi_0 - Z(0) \in \mathcal{C}^{-\eta}(\mathbb{T}^2)$ (valid since $Z(0) \in \mathcal{C}^{-\kappa} \hookrightarrow \mathcal{C}^{-\eta}$).

**Theorem (Local well-posedness of 2D $\Phi^4_2$).** Almost surely, there exists a strictly positive maximal existence time $T^* = T^*(v_0, \mathbb{Z}) \in (0, T_0]$ and a unique mild solution $v \in C((0, T^*), \mathcal{C}^\beta(\mathbb{T}^2))$ satisfying $\sup_{t \in (0, T]} t^{(\beta + \eta)/2} \|v(t)\|_{\mathcal{C}^\beta} < \infty$ for every $T < T^*$ to

$$
v(t) = e^{t(\Delta - 1)} v_0 - \int_0^t e^{(t - s)(\Delta - 1)} \Bigl(v(s)^3 + 3 v(s)^2 Z(s) + 3 v(s) :\!Z^2(s)\!: + :\!Z^3(s)\!:\Bigr)\, ds.
$$

Moreover:

1. *(Continuous dependence and mollifier universality.)* The maximal time $T^*$ is lower semicontinuous in $(v_0, \mathbb{Z})$, and for every fixed $T < T^*$ the solution map $(v_0, \mathbb{Z}) \mapsto v|_{[0, T]}$ is locally Lipschitz in the weighted space; in particular, the regularized solutions $\phi_\varepsilon = Z_\varepsilon + v_\varepsilon$ converge in probability on $[0, T]$ to $\phi := Z + v$ independently of the mollifier $\rho$;
2. *(Blow-up criterion.)* If $T^* < T_0$, then $\lim_{t \uparrow T^*} \|v(t)\|_{\mathcal{C}^{-\eta}} = \infty$.

## Depends on

- [Da Prato–Debussche decomposition for the 2D dynamic $\Phi^4_2$ equation](da-prato-debussche-decomposition-for-2d-phi4.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md)

## Proof depends on

- [Da Prato–Debussche decomposition for the 2D dynamic $\Phi^4_2$ equation](da-prato-debussche-decomposition-for-2d-phi4.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md)

## Sources

- G. Da Prato and A. Debussche, *Strong solutions to the stochastic quantization equations*, Ann. Probab. 31 (2003), 1900–1916, Section 3, Theorem 3.3, [Project Euclid](https://doi.org/10.1214/aop/1068646370).
- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, Section 4, [Project Euclid](https://doi.org/10.1214/16-AOP1116).
