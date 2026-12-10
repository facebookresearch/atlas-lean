# Rushbrooke and Griffiths thermodynamic exponent inequalities

Purely from joint concavity of the free energy $f(T, h)$, without assuming any scaling hypothesis, the low-temperature critical exponents satisfy Rushbrooke's inequality $\alpha' + 2\beta + \gamma' \ge 2$ and Griffiths' inequality $\alpha' + \beta(1 + \delta) \ge 2$.

Let $f(T, h)$ be the equilibrium free-energy density of a ferromagnetic system on a neighborhood of $(T_c, 0)$ ($T_c > 0$), assumed jointly concave in $(T, h)$ (thermodynamic stability) and twice continuously differentiable for $T < T_c$, $h > 0$. Write $m(T, h) = -\partial_h f(T, h) \ge 0$ (nondecreasing in $h$ by concavity, and assumed nonincreasing in $T$ for $h > 0$), spontaneous magnetization $m_0(T) = \lim_{h \downarrow 0} m(T, h)$, zero-field constant-field specific heat $c_H(T) = -T \partial_T^2 f(T, 0)$, and low-temperature susceptibility $\chi_T(T) = \partial_h m(T, 0^+)$. With reduced temperature $t = (T - T_c)/T_c < 0$, suppose the low-temperature critical exponents $\alpha', \beta, \gamma', \delta$ exist as power-law limits as $-t = (T_c - T)/T_c \downarrow 0$ and $h \downarrow 0$ (with $\beta > 0$, $\delta > 1$, and $-dm_0/dT \asymp (-t)^{\beta - 1}$).

**Theorem (Rushbrooke, 1963; Griffiths, 1965).**

1. (Thermodynamic stability identity.) Because $c_M(T) = c_H(T) - T (\partial_T m_0)^2 / \chi_T(T) \ge 0$ (concavity of $f$ in $(T, h)$ implies nonnegative determinant of $-D^2 f$), for every $T < T_c$ with $\chi_T(T) > 0$,

$$
c_H(T)\, \chi_T(T) \ge T \Big(\frac{d m_0}{dT}\Big)^2.
$$

2. (Rushbrooke inequality.) Taking logarithms as $T \uparrow T_c$ (using $m_0(T) \asymp (T_c - T)^\beta$, $c_H(T) \asymp (T_c - T)^{-\alpha'}$, $\chi_T(T) \asymp (T_c - T)^{-\gamma'}$) yields

$$
\alpha' + 2\beta + \gamma' \ge 2.
$$

3. (Griffiths inequality.) Integrating concavity of $f(T, h)$ along the critical isotherm $T = T_c$ and along $h = 0$ for $T < T_c$ yields

$$
\alpha' + \beta(1 + \delta) \ge 2.
$$

## Depends on

- [Critical exponents and Widom's scaling hypothesis](critical-exponents-and-widom-scaling-hypothesis.md): definitions of the static critical exponents $(\alpha', \beta, \gamma', \delta)$

## Proof depends on

- [Critical exponents and Widom's scaling hypothesis](critical-exponents-and-widom-scaling-hypothesis.md): logarithmic power-law exponent definitions

## Sources

- G. S. Rushbrooke, "On the thermodynamics of the critical region for the Ising problem", *Journal of Chemical Physics* 39 (1963), 842–843, [doi:10.1063/1.1734338](https://doi.org/10.1063/1.1734338).
- R. B. Griffiths, "Thermodynamic inequality near the critical point for ferromagnets and fluids", *Physical Review Letters* 14 (1965), 623–624, [doi:10.1103/PhysRevLett.14.623](https://doi.org/10.1103/PhysRevLett.14.623).
- H. E. Stanley, *Introduction to Phase Transitions and Critical Phenomena*, Oxford University Press, 1971, Chapter 4, §§4.1–4.3, [ISBN 978-0-19-505316-6](https://global.oup.com/academic/product/introduction-to-phase-transitions-and-critical-phenomena-9780195053166).
