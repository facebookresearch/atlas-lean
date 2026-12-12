# Landau free-energy functional and classical mean-field exponents

Minimizing the $\mathbb{Z}_2$-symmetric quartic Landau potential $f_L(m; t, h) = \frac{1}{2} a t m^2 + \frac{1}{4} u m^4 - h m$ ($a, u > 0$) yields exact classical mean-field critical exponents $\alpha = 0$, $\beta = 1/2$, $\gamma = 1$, and $\delta = 3$.

Fix positive constants $a > 0$ and $u > 0$. For reduced temperature $t \in \mathbb{R}$ and external field $h \in \mathbb{R}$, define the quartic $\mathbb{Z}_2$-symmetric Landau free-energy density for a scalar order parameter $m \in \mathbb{R}$ by

$$
f_L(m; t, h) = \frac{1}{2}\, a t\, m^2 + \frac{1}{4}\, u\, m^4 - h m,
\qquad
f_{\mathrm{eq}}(t, h) = \min_{m \in \mathbb{R}} f_L(m; t, h).
$$

**Theorem (Landau theory of continuous phase transitions).** Every global minimizer satisfies the cubic equation of state $a t\, m + u\, m^3 = h$, and:

1. (Spontaneous order parameter, $\beta = 1/2$.) At $h = 0$, the unique minimizer for $t \ge 0$ is $m = 0$, while for $t < 0$ the minimizers are

$$
m^*(t) = \pm \sqrt{\frac{a (-t)}{u}} \propto (-t)^{1/2}.
$$

2. (Specific-heat jump, $\alpha = 0$.) At $h = 0$, $f_{\mathrm{eq}}(t, 0) = 0$ for $t \ge 0$ and $f_{\mathrm{eq}}(t, 0) = -a^2 t^2 / (4u)$ for $t < 0$, so $-\partial_t^2 f_{\mathrm{eq}}(t, 0)$ jumps from $0$ ($t > 0$) to $a^2 / (2u)$ ($t < 0$).

3. (Susceptibility divergence, $\gamma = 1$.) The zero-field susceptibility $\chi(t) = \partial_h m(t, 0^+)$ satisfies

$$
\chi(t) = \frac{1}{a t} \quad (t > 0),
\qquad
\chi(t) = \frac{1}{2 a (-t)} \quad (t < 0).
$$

4. (Critical isotherm, $\delta = 3$.) At $t = 0$, the unique minimizer for $h \in \mathbb{R}$ is $m(0, h) = \operatorname{sgn}(h) (|h| / u)^{1/3}$.

Expanding the Curie–Weiss variational potential around $m = 0$,

$$
-\Phi_\beta(m) = I(m) - \frac{\beta}{2} m^2 = \frac{1}{2}(1 - \beta) m^2 + \frac{1}{12} m^4 + O(m^6),
$$

recovers $f_L$ with $t = 1 - \beta$, $a = 1$, and $u = 1/3$.

## Depends on

- [Critical scaling m*(beta) ~ sqrt(3(beta - 1)) and second-order transition](../curie-weiss-worked-capstone/curie-weiss-critical-scaling-and-phase-transition.md): Curie–Weiss critical scaling providing the microscopic realization of Landau theory

## Proof depends on

- [Critical scaling m*(beta) ~ sqrt(3(beta - 1)) and second-order transition](../curie-weiss-worked-capstone/curie-weiss-critical-scaling-and-phase-transition.md): cubic Taylor expansion around the critical point

## Sources

- L. D. Landau and E. M. Lifshitz, *Statistical Physics, Part 1*, 3rd ed., Pergamon Press, 1980, Chapter XIV, §§142–144, [doi:10.1016/C2009-0-24487-4](https://doi.org/10.1016/C2009-0-24487-4).
- N. Goldenfeld, *Lectures on Phase Transitions and the Renormalization Group*, CRC Press, 2018 (reprint of 1992 Addison-Wesley ed.), Chapter 5, §§5.1–5.4, [doi:10.1201/9780429493492](https://doi.org/10.1201/9780429493492).
