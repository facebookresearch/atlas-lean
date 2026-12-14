# Global well-posedness and coming down from infinity for 2D $\Phi^4_2$

The defocusing cubic nonlinearity $-v^3$ prevents finite-time blow-up in 2D $\Phi^4_2$: solutions exist globally for every initial distribution in $\mathcal{C}^{-\eta}(\mathbb{T}^2)$ ($\eta < 2/3$), leave the $\Phi^4_2$ Gibbs measure invariant, and satisfy a priori bounds independent of the initial condition.

Let $\eta \in (0, 2/3)$, let $\phi_0 \in \mathcal{C}^{-\eta}(\mathbb{T}^2)$ be deterministic, and let $\phi = Z + v$ be the local Da Prato–Debussche solution of $(\partial_t - \Delta + 1)\phi = -:\!\phi^3\!: + \xi$ on $\mathbb{T}^2$. Let $\mu_{\mathrm{GFF}}$ denote the massive periodic Gaussian free field on $\mathbb{T}^2$ with covariance $\frac{1}{2}(1 - \Delta)^{-1}$, and let $\nu(d\phi) = Z_\nu^{-1} \exp\bigl(-\frac{1}{2}\int_{\mathbb{T}^2} :\!\phi^4(x)\!:\,dx\bigr)\,\mu_{\mathrm{GFF}}(d\phi)$ be the $\Phi^4_2$ Euclidean quantum field measure on $\mathbb{T}^2$.

**Theorem (Global well-posedness and coming down from infinity for $\Phi^4_2$).**

1. *(Global existence for every initial datum.)* Almost surely, the maximal existence time is $T^* = +\infty$, so $\phi = Z + v$ exists uniquely on $[0, \infty)$ for every initial condition $\phi_0 \in \mathcal{C}^{-\eta}(\mathbb{T}^2)$.
2. *(Coming down from infinity.)* For every $0 < t_0 < T < \infty$ and $\kappa > 0$, there exists a finite random constant $C(t_0, T, \kappa, \mathbb{Z})$ independent of the initial condition $\phi_0$ such that

$$
\sup_{t \in [t_0, T]} \|v(t)\|_{L^2(\mathbb{T}^2)} + \sup_{t \in [t_0, T]} \|\phi(t)\|_{\mathcal{C}^{-\kappa}(\mathbb{T}^2)} \le C(t_0, T, \kappa, \mathbb{Z}).
$$

3. *(Invariance of the $\Phi^4_2$ measure.)* The Markov semigroup of $\phi$ leaves the $\Phi^4_2$ Gibbs measure $\nu$ invariant and reversible.

## Depends on

- [Local well-posedness of the 2D $\Phi^4_2$ equation via Da Prato–Debussche](local-well-posedness-of-2d-phi4-via-da-prato-debussche.md)

## Proof depends on

- [Local well-posedness of the 2D $\Phi^4_2$ equation via Da Prato–Debussche](local-well-posedness-of-2d-phi4-via-da-prato-debussche.md)

## Expansion

Decompose the global well-posedness of 2D $\Phi^4_2$ into three concrete milestones:
1. **$L^{2m}$ energy testing of the Da Prato–Debussche remainder:** test the remainder equation with $v^{2m-1}$ for large integer $m$, absorbing lower-order products $v^{2m-1} :\!Z^k\!:$ into the damping terms $\int |\nabla(v^m)|^2$ and $\int v^{2m+2}$ via Besov duality and Young's inequality (Mourrat–Weber 2017, Section 5).
2. **Differential inequality for coming down from infinity:** derive $\frac{d}{dt}\|v(t)\|_{L^{2m}}^{2m} + c \|v(t)\|_{L^{2m}}^{2m + 2} \le C(\mathbb{Z})$ and integrate this superlinear ODI to get a bound at $t = t_0 > 0$ independent of $\|v_0\|$ (Mourrat–Weber 2017, Section 6).
3. **Bootstrap to Besov norms and Gibbs invariance:** upgrade $L^{2m}$ bounds to $\mathcal{C}^\beta$ bounds via parabolic Schauder estimates to rule out blow-up, and pass to the limit in the finite-dimensional Galerkin invariant measures to establish invariance of $\nu$ (Da Prato–Debussche 2003, Section 4).

## Sources

- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, Theorem 1.1 and Section 6, [Project Euclid](https://doi.org/10.1214/16-AOP1116).
- G. Da Prato and A. Debussche, *Strong solutions to the stochastic quantization equations*, Ann. Probab. 31 (2003), 1900–1916, Section 4, Theorem 4.1, [Project Euclid](https://doi.org/10.1214/aop/1068646370).
