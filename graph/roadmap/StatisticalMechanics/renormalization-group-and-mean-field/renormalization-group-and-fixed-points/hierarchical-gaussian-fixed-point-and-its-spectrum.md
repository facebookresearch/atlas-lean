# Gaussian solution of the hierarchical equation and the spectrum of its linearization

The main integral equation of hierarchical models has a Gaussian solution; in Dyson's case $r = 2$ the linearized transformation at it has the eigenvalues $2 c^{-k}$, with Hermite polynomials as eigenvectors.

Fix $r$, $g$, $h$ and $c$ as for the [main integral equation of hierarchical models](hierarchical-main-integral-equation-and-thermodynamic-stability.md).

**Theorem (Bleher–Sinai).**

1. (Gaussian solution.) For every $\beta > 0$ the main integral equation has the solution $f(z; \beta) = \sqrt{a_0(\beta)/\pi}\, e^{-a_0(\beta) z^2}$ with $a_0(\beta) = \frac{g + h}{r - c}\,\beta$. Solutions for different $\beta$ are related by $f(z; \beta_1) = \sqrt{\beta_2/\beta_1}\, f\bigl(z \sqrt{\beta_2/\beta_1}; \beta_2\bigr)$.
2. (Spectrum, $r = 2$.) Let $1 < c < 2$ and let $A$ be the transformation of even functions

$$
(A f)(z) = \frac{1}{\sqrt \pi} \int_{-\infty}^{\infty} e^{-u^2} f\Bigl(\frac{z}{\sqrt c} + u\Bigr) f\Bigl(\frac{z}{\sqrt c} - u\Bigr)\, du.
$$

The constant function $f \equiv 1$ is a fixed point of $A$, and the linearized operator of $A$ at $f \equiv 1$ is

$$
(L_1 g)(z) = \frac{2}{\sqrt \pi} \int_{-\infty}^{\infty} e^{-u^2} g\Bigl(\frac{z}{\sqrt c} - u\Bigr)\, du.
$$

On even functions, $L_1$ has the eigenvalues $2, 2c^{-1}, 2c^{-2}, \dots, 2c^{-k}, \dots$; the eigenvector of $2c^{-k}$ is the even Hermite polynomial of degree $2k$ for the weight $\exp(-\gamma z^2)$, $\gamma = 1 - c^{-1}$, and these polynomials are orthogonal for that weight. The eigenvalue $2c^{-k}$ with $k \ge 1$ equals $1$ exactly at $c = 2^{1/k}$; the *critical values* of $c$ are $c_k = 2^{1/(k+1)}$, $k = 1, 2, \dots$.

## Depends on

- [Main integral equation of hierarchical models and thermodynamically stable solutions](hierarchical-main-integral-equation-and-thermodynamic-stability.md)

## Proof depends on

None. Item 1 is checked by Gaussian integration. In item 2, $A 1 = 1$ since $\int e^{-u^2} du = \sqrt\pi$, and $L_1$ is the derivative $\frac{d}{d\varepsilon} A(1 + \varepsilon g)|_{\varepsilon = 0}$ (the two terms agree after $u \mapsto -u$). $L_1$ maps the even polynomials of degree at most $2k$ to themselves and multiplies the leading coefficient by $2 c^{-k}$, and it is symmetric in $L^2(\mathbb{R}; e^{-\gamma z^2}\, dz)$ because $\gamma + c^{-1} = 1$; so its even polynomial eigenvectors are the orthogonal polynomials of that weight.

## Remarks

The source's claims beyond the statement above:

- "After normalization of the solution of (2.1) we shall obtain the solution of the initial equation (1.3) for $\beta = (2 - c)/(2c)$", and the fixed point $f \equiv 1$ "corresponds to the Gaussian solution of (1.3)" (Bleher–Sinai 1975, §2); here (2.1) is the equation $f = A f$ and (1.3) the main integral equation.
- "For $c < c_k$ and close to $c_k$ the point $f \equiv 1$ has $(k+1)$-dimensional unstable eigenspace. Accordingly, the new solution must have $k$-dimensional unstable eigenspace for these values of $c$" (Bleher–Sinai 1975, §2).
- For general $r$, Bleher and Sinai (1973, §2) describe the differential at the Gaussian fixed point as "a compact selfadjoint operator" on a weighted space of even square-integrable functions, with spectrum $r, r/c, r/c^2, r/c^3, \dots$ and Hermite eigenfunctions, and note: "If $c > \sqrt r$ then all other eigenvalues are less than one", that is, all but $r$ and $r/c$.

## Sources

- P. M. Bleher and Ya. G. Sinai, "Critical indices for Dyson's asymptotically-hierarchical models", *Communications in Mathematical Physics* 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331): §1 (the Gaussian solution and the relation between solutions for different $\beta$, p. 248) and §2 ((2.1), the operator $L_1$, its eigenvalues and Hermite eigenvectors, and the critical values $c_k$, pp. 249–250). The source calls $L_1$ "the Gauss integral operator" and states its spectrum citing Bateman and Erdélyi, *Higher transcendental functions*, Vol. II.
- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604): §2 (pp. 26–27), for the spectrum for general $r$.
