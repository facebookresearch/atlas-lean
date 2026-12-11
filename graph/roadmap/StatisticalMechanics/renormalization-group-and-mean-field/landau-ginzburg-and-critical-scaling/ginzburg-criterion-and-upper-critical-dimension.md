# Ginzburg criterion and upper critical dimension d_u = 4

Comparing integrated Gaussian order-parameter fluctuations over a correlation volume $\xi^d$ to the squared mean-field order parameter yields a dimensionless ratio scaling as $|t|^{(d-4)/2}$, showing mean-field theory breaks down near criticality for $d < 4$.

Consider the $d$-dimensional Landau–Ginzburg $\phi^4$ functional with parameters $c, a, u > 0$ at $t < 0$ ($h = 0$), where the mean-field order parameter is $(m^*)^2 = a(-t)/u$ and the Ornstein–Zernike correlation length is $\xi(t) = \sqrt{c / (2 a (-t))}$. Define the *Ginzburg fluctuation ratio* $Q_G(t)$ as the ratio of the integrated fluctuation variance inside a correlation ball $B(0, \xi)$ to the squared uniform magnetization over that ball (in units $k_B T_c = 1$):

$$
Q_G(t) := \frac{\int_{|x| \le \xi(t)} G(x)\, d^d x}{\int_{|x| \le \xi(t)} (m^*)^2\, d^d x}.
$$

**Theorem (Ginzburg, 1960).** Using the Ornstein–Zernike scaling $G(x) = c^{-1} \xi^{2 - d} g(|x|/\xi)$ (with finite positive integral $I_d = \int_{|y| \le 1} g(|y|)\,d^d y$ for every $d \ge 1$) and $(m^*)^2 = a(-t)/u$,

$$
Q_G(t) = C_d\, \frac{\xi(t)^{2 - d}}{c\, (m^*)^2} = C_d'\, \frac{u}{c^{d/2}\, a^{2 - d/2}}\, |t|^{(d - 4)/2}
$$

for explicit positive geometric constants $C_d, C_d'$ depending only on $d$.

Consequently:

1. For $d > 4$, $Q_G(t) \to 0$ as $t \uparrow 0$, so fluctuations are negligible asymptotically and mean-field critical exponents are self-consistent.
2. For $d < 4$, $Q_G(t) \to +\infty$ as $t \uparrow 0$, so the Gaussian approximation breaks down inside the Ginzburg window $|t| \lesssim t_G \sim (u / (c^{d/2} a^{2 - d/2}))^{2/(4-d)}$.
3. At $d = 4$, $Q_G(t)$ is independent of $t$ (marginal).

## Remarks

- *Heuristic prediction (attributed to the renormalization group).* $d_u = 4$ is the upper critical dimension of the $\phi^4$ universality class, and logarithmic corrections to mean-field behaviour arise there beyond the Gaussian approximation. This is a renormalization-group prediction for the interacting theory, not a consequence of the Gaussian computation above.

## Depends on

- [Landau free-energy functional and classical mean-field exponents](landau-free-energy-and-mean-field-exponents.md): uniform Landau order parameter $(m^*)^2 = a(-t)/u$
- [Landau–Ginzburg functional and Ornstein–Zernike correlation length](landau-ginzburg-functional-and-ornstein-zernike.md): Landau–Ginzburg functional, Ornstein–Zernike propagator $G(x)$, and $\xi(t)$

## Proof depends on

- [Landau free-energy functional and classical mean-field exponents](landau-free-energy-and-mean-field-exponents.md): scaling of $(m^*)^2$ with $-t$
- [Landau–Ginzburg functional and Ornstein–Zernike correlation length](landau-ginzburg-functional-and-ornstein-zernike.md): scaling form of $G(x)$ and $\xi(t) = \sqrt{c / (2a(-t))}$

## Sources

- V. L. Ginzburg, "Some remarks on phase transitions of the second kind and the microscopic theory of ferroelectric materials", *Soviet Physics Solid State* 2 (1961), 1824–1834 (Russian original 1960).
- N. Goldenfeld, *Lectures on Phase Transitions and the Renormalization Group*, CRC Press, 2018 (reprint of 1992 Addison-Wesley ed.), Chapter 6, §6.5, [doi:10.1201/9780429493492](https://doi.org/10.1201/9780429493492).
- M. Kardar, *Statistical Physics of Fields*, Cambridge University Press, 2007, Chapter 3, §3.4, [doi:10.1017/CBO9780511815881](https://doi.org/10.1017/CBO9780511815881).
