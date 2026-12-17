# Falkner–Skan similarity equation for wedge boundary layers

For a power-law outer velocity $U_e(x) = C x^m$ ($C > 0$, $m > -1/2$), the Prandtl boundary-layer equations reduce to the Falkner–Skan ODE $f''' + f f'' + \beta(1 - (f')^2) = 0$ with $\beta = 2m/(m+1)$, distinguishing attached accelerating flows ($\beta \ge 0$) from adverse-gradient separation.

**Theorem (Falkner–Skan).** Let $C > 0$, $\nu > 0$, and $m > -1/2$, and prescribe the outer potential-flow speed $U_e(x) = C x^m$ on $x > 0$ (corresponding to inviscid flow past a wedge of half-angle $\frac{\pi}{2}\beta$ where $\beta = \frac{2m}{m+1} \in (-2, 2)$). Define the similarity variable and stream function

$$
\eta = y\sqrt{\frac{m + 1}{2}\frac{U_e(x)}{\nu x}}, \qquad \psi(x, y) = \sqrt{\frac{2}{m + 1}\nu x U_e(x)}\,f(\eta).
$$

Then $(u, v) = (\partial_y\psi, -\partial_x\psi)$ solves the steady Prandtl boundary-layer equations with no-slip and outer matching if and only if $f$ solves the **Falkner–Skan boundary-value problem**:

$$
f''' + f f'' + \beta\big(1 - (f')^2\big) = 0 \quad (\eta \ge 0), \qquad f(0) = f'(0) = 0, \qquad \lim_{\eta \to \infty} f'(\eta) = 1.
$$

For every $\beta \ge 0$ (favorable or zero pressure gradient, with $\beta = 0$ recovering Blasius up to the constant factor $\sqrt{2}$ in $\eta$), there is a unique solution satisfying $0 < f' < 1$ and $f'' > 0$ on $(0, \infty)$. For adverse pressure gradients $\beta < 0$, a critical separation threshold $\beta_c \approx -0.19884$ exists such that solutions with $f''(0) > 0$ exist for $\beta_c < \beta < 0$, wall shear vanishes ($f''(0) = 0$, incipient separation) at $\beta = \beta_c$, and no monotone attached solution with $0 \le f' \le 1$ exists for $\beta < \beta_c$.

## Context

Umbrella graduate boundary-layer theorem generalizing Blasius flat-plate flow to favorable and adverse pressure gradients and capturing laminar boundary-layer separation.

## Depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)
- [Blasius similarity reduction for the flat-plate boundary layer](blasius-similarity-reduction.md)

## Proof depends on

- [Prandtl two-dimensional laminar boundary-layer equations](prandtl-laminar-boundary-layer-equations.md)
- [The Blasius boundary-value problem has exactly one solution](blasius-boundary-value-problem-has-exactly-one-solution.md)

## Expansion

Decompose this umbrella node into three separate statements: (1) the exact algebraic similarity reduction of Prandtl's PDE under $U_e(x) = C x^m$ to the Falkner–Skan ODE; (2) Weyl–Hartman–Coppel existence and uniqueness of a strictly increasing solution ($0 \le f' < 1$, $f'' > 0$) for all $\beta \ge 0$ via shooting or fixed-point iteration; and (3) existence of the critical separation value $\beta_c < 0$ with $f''(0) = 0$ and nonexistence of monotone solutions below $\beta_c$ (Hartman 1964, Coppel 1960).

## Sources

- V. M. Falkner and S. W. Skan, "Solutions of the boundary-layer equations", *Philosophical Magazine* 12, 865–896 (1931), [doi.org](https://doi.org/10.1080/14786443109461870).
- W. A. Coppel, "On a differential equation of boundary-layer theory", *Philosophical Transactions of the Royal Society of London A* 253, 101–136 (1960), [doi.org](https://doi.org/10.1098/rsta.1960.0019).
- H. Schlichting and K. Gersten, *Boundary-Layer Theory*, 9th ed. (Springer, 2017), Section 7.2.2, pp. 172–174, [doi.org](https://doi.org/10.1007/978-3-662-52919-5).
- P. Hartman, *Ordinary Differential Equations* (Wiley, 1964), Chapter XIV, Section 6.
