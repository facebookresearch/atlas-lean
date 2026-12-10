# Critical exponents and Widom's scaling hypothesis

Static critical behavior near a continuous phase transition is summarized by six exponents $(\alpha, \beta, \gamma, \delta, \nu, \eta)$; Widom's scaling hypothesis posits that the singular free-energy density is a generalized homogeneous function $f_s(b^{y_t} t, b^{y_h} h) = b^d f_s(t, h)$.

Consider a $d$-dimensional equilibrium system near a continuous critical point $(t, h) = (0, 0)$, where $t = (T - T_c)/T_c$ is the reduced temperature and $h$ is the ordering field, with free-energy density $f(t, h) = f_{\mathrm{reg}}(t, h) + f_s(t, h)$ (regular plus singular part), magnetization $m(t, h) = -\partial_h f(t, h)$, zero-field specific heat $c(t) = -T \partial_T^2 f(t, 0)$, zero-field susceptibility $\chi(t) = \partial_h m(t, 0)$, and connected two-point correlation function $G(x; t, h)$.

1. **Static critical exponents.** A real number $\theta$ is the critical exponent of a positive observable $A(x)$ as $x \downarrow 0$ (respectively as $x \to +\infty$), written $A(x) \asymp x^\theta$, if $\lim_{x \downarrow 0} \frac{\log A(x)}{\log x} = \theta$ (respectively $\lim_{x \to \infty} \frac{\log A(x)}{\log x} = \theta$). The six standard static exponents (assuming symmetric upper/lower values $\alpha = \alpha'$, $\gamma = \gamma'$, $\nu = \nu'$) are defined by:

$$
c(t) \asymp |t|^{-\alpha} \; (h = 0), \qquad m(t, 0^+) \asymp (-t)^\beta \; (t \uparrow 0), \qquad \chi(t) \asymp |t|^{-\gamma} \; (h = 0),
$$

$$
m(0, h) \asymp |h|^{1/\delta} \; (t = 0), \qquad \xi(t) \asymp |t|^{-\nu} \; (h = 0), \qquad G(x; 0, 0) \asymp |x|^{-(d - 2 + \eta)} \; (|x| \to \infty),
$$

where the correlation length is defined from the two-point function $G$ by $\xi(t)^{-1} = -\lim_{|x| \to \infty} |x|^{-1} \log G(x; t, 0)$.

2. **Widom scaling hypothesis.** The singular free-energy density $f_s(t, h)$ satisfies *Widom's generalized homogeneity hypothesis* with positive scaling dimensions $y_t > 0$ and $y_h > 0$ if for all $b > 0$ and all small $(t, h) \neq (0, 0)$,

$$
f_s(t, h) = b^{-d}\, f_s\big(b^{y_t} t,\, b^{y_h} h\big),
$$

together with correlation-function homogeneity $G(x; t, h) = b^{-2(d - y_h)}\, G(x/b; b^{y_t} t, b^{y_h} h)$ for $|x| \gg 1$.

## Depends on

- [Landau free-energy functional and classical mean-field exponents](landau-free-energy-and-mean-field-exponents.md): mean-field values $(\alpha, \beta, \gamma, \delta) = (0, 1/2, 1, 3)$
- [Landau–Ginzburg functional and Ornstein–Zernike correlation length](landau-ginzburg-functional-and-ornstein-zernike.md): correlation length $\xi$ and two-point function $G(x)$

## Proof depends on

- [Landau free-energy functional and classical mean-field exponents](landau-free-energy-and-mean-field-exponents.md): definitions of $m, c, \chi$ as derivatives of $f(t, h)$

## Sources

- B. Widom, "Equation of state in the neighborhood of the critical point", *Journal of Chemical Physics* 43 (1965), 3898–3905, [doi:10.1063/1.1696618](https://doi.org/10.1063/1.1696618).
- H. E. Stanley, *Introduction to Phase Transitions and Critical Phenomena*, Oxford University Press, 1971, Chapters 3 and 11, [ISBN 978-0-19-505316-6](https://global.oup.com/academic/product/introduction-to-phase-transitions-and-critical-phenomena-9780195053166).
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 3, §3.4, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
