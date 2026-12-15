# Gaussian solution of the main integral equation of hierarchical models

For every inverse temperature, the main integral equation of hierarchical models has a centered Gaussian solution, whose variance is fixed by the quadratic form and the parameter $c$.

Fix $r$, $g$, $h$ and $c$ as for the [main integral equation of hierarchical models](hierarchical-main-integral-equation-and-thermodynamic-stability.md): $1 < c < r$, $h + g > 0$ and $rg + ch > 0$.

**Theorem (Bleher–Sinai).** For every $\beta > 0$ the main integral equation has the solution

$$
f(z; \beta) = \sqrt{\frac{a_0(\beta)}{\pi}}\, e^{-a_0(\beta) z^2}, \qquad a_0(\beta) = \frac{g + h}{r - c}\,\beta.
$$

## Depends on

- [Main integral equation of hierarchical models and thermodynamically stable solutions](hierarchical-main-integral-equation-and-thermodynamic-stability.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above, for $r = 2$ and the form $c((t_1 + t_2)/2)^2$ of [its non-Gaussian solutions](bleher-sinai-non-gaussian-hierarchical-fixed-points.md). "The substitution $f(z; \beta) = f_1(z; \beta) \exp(-a_0(\beta) z^2)$, $a_0(\beta) = \beta c/(2 - c)$ reduces the latter equation to the equation $f(z; \beta) = L_c \int_{-\infty}^{\infty} e^{-2a_0(\beta) u^2} f(z/\sqrt c + u; \beta) f(z/\sqrt c - u; \beta)\, du$." (§2). "After normalization of the solution of (2.1) we shall obtain the solution of the initial equation (1.3) for $\beta = (2 - c)/(2c)$." (§2), where (2.1) is $f(z) = (1/\sqrt\pi) \int_{-\infty}^{\infty} e^{-u^2} f(z/\sqrt c + u) f(z/\sqrt c - u)\, du = A f$. "It has an obvious solution $f \equiv 1$ which corresponds to the Gaussian solution of (1.3)." (§2). "The linearized operator $L_1$ corresponding to $f(z) \equiv 1$ takes the form $L_1 g(z) = (2/\sqrt\pi) \int_{-\infty}^{\infty} e^{-u^2} g(z/\sqrt c - u)\, du$. This operator is known as the Gauss integral operator (see [11]). We consider its action in the space of even functions $f$. Its eigenvalues are equal to $2, 2c^{-1}, 2c^{-2}, \dots, 2c^{-k}, \dots$. The corresponding eigenvectors are the Hermite polynomials, which are orthogonal with the weight $\exp(-\gamma z^2)$, $\gamma = 1 - c^{-1}$. Thus, the critical values of $c$ near which one can expect the appearance of new solutions have the form $c_k = 2^{1/(k+1)}$, $k = 1, 2, \dots$." (Bleher–Sinai 1975, §2), where [11] is H. Bateman and A. Erdélyi, *Higher transcendental functions*, Vol. II. The later sections work in "the Hilbert space $L^2_{ev}(R^1; \exp(-\gamma z^2))$ of even square-integrable functions with the weight $\exp(-\gamma z^2)$" (§4).

## Sources

- P. M. Bleher and Ya. G. Sinai, "Critical indices for Dyson's asymptotically-hierarchical models", *Communications in Mathematical Physics* 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331): §1 (the Gaussian solution, p. 248) and §2 ((2.1) and the operator $L_1$, pp. 249–250).
- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604): §2 (the Gaussian fixed point $e_\beta(z)$ with $a_0(\beta) = (g + h)\beta/(r - c)$, p. 26).
