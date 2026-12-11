# Hawking Bogoliubov Boltzmann ratio

In the damped exponential-peeling model $u(v) = -\kappa^{-1}\ln((v_H - v)/A)$ ($v < v_H$, $\kappa > 0$, $A > 0$), the squared-modulus ratio of the negative- and positive-frequency Bogoliubov overlap integrals converges as the damping vanishes to the Boltzmann factor $e^{-2\pi\omega/\kappa}$, independent of incoming frequency $\omega'$ and affine scale $A$.

Fix positive real parameters $\omega > 0$, $\omega' > 0$, $\kappa > 0$, and $A > 0$. Under the stipulated exponential-peeling ray relation on $v < v_H$ (which in Hawking's collapse derivation holds asymptotically near the horizon-forming ray $v \to v_H^-$), define for every damping parameter $\varepsilon > 0$ the positive- and negative-frequency mode-overlap integrals

$$
I_\alpha(\omega, \omega', \kappa, A, \varepsilon) = \int_0^\infty \left(\frac{x}{A}\right)^{i\omega/\kappa} e^{-(\varepsilon + i\omega')x}\,dx, \qquad I_\beta(\omega, \omega', \kappa, A, \varepsilon) = \int_0^\infty \left(\frac{x}{A}\right)^{i\omega/\kappa} e^{-(\varepsilon - i\omega')x}\,dx .
$$

Then as $\varepsilon \downarrow 0$,

$$
\frac{|I_\beta(\omega, \omega', \kappa, A, \varepsilon)|^2}{|I_\alpha(\omega, \omega', \kappa, A, \varepsilon)|^2} \longrightarrow e^{-2\pi\omega/\kappa} .
$$

## Depends on

None.

## Proof depends on

- [Complex Laplace–Mellin Gamma integral](../../../Analysis/special-functions/gamma-function/euler-gamma-function/complex-laplace-mellin-gamma-integral.md): closed-form evaluation of $I_\alpha$ and $I_\beta$ on $\mathrm{Re}(z) > 0$
- [Gamma product on the line $1 + i\mathbb{R}$](../../../Analysis/not-yet-classified/gamma-one-add-mul-i-mul-gamma-one-sub-mu.md): positivity of $|\Gamma(1 + i\omega/\kappa)|^2 = \pi(\omega/\kappa)/\sinh(\pi\omega/\kappa)$

## Expansion

Applying the [complex Laplace–Mellin Gamma integral](../../../Analysis/special-functions/gamma-function/euler-gamma-function/complex-laplace-mellin-gamma-integral.md) with $a = 1 + i\omega/\kappa$ and $z = \varepsilon \pm i\omega'$ evaluates both integrals to $A^{-i\omega/\kappa}(\varepsilon \pm i\omega')^{-(1 + i\omega/\kappa)}\Gamma(1 + i\omega/\kappa)$. Writing $\arg(\varepsilon \pm i\omega') = \pm\arctan(\omega'/\varepsilon) \in (-\pi/2, \pi/2)$ cancels $|A^{-i\omega/\kappa}| = 1$, $|\varepsilon \pm i\omega'|^{-2}$, and $|\Gamma(1 + i\omega/\kappa)|^2 > 0$ to yield the finite-$\varepsilon$ ratio $\exp(-(4\omega/\kappa)\arctan(\omega'/\varepsilon))$. Letting $\varepsilon \downarrow 0$ sends $\arctan(\omega'/\varepsilon) \to \pi/2$ and gives the limit $e^{-2\pi\omega/\kappa}$.

## Sources

- NIST Digital Library of Mathematical Functions (DLMF), §5.9, Eq. 5.9.1 (complex Gamma integral on $\mathrm{Re}(z) > 0$). [DLMF 5.9](https://dlmf.nist.gov/5.9)
- S. W. Hawking, "Particle creation by black holes", *Communications in Mathematical Physics* 43 (1975), 199–220, §2. [doi:10.1007/BF02345020](https://doi.org/10.1007/BF02345020)
- R. M. Wald, "On particle creation by black holes", *Communications in Mathematical Physics* 45 (1975), 9–34. [doi:10.1007/BF01609863](https://doi.org/10.1007/BF01609863)
- N. D. Birrell and P. C. W. Davies, *Quantum Fields in Curved Space*, Cambridge University Press, 1982, §8.1. [doi:10.1017/CBO9780511622632](https://doi.org/10.1017/CBO9780511622632)
