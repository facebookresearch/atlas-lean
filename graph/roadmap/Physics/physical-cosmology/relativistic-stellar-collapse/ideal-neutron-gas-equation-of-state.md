# Equation of state of a cold ideal neutron gas

The Oppenheimer–Volkoff equation of state treats dense matter as a zero-temperature gas of free neutrons. Energy density and pressure are explicit functions of the Fermi momentum: a $5/3$ polytrope at low density, approaching $p = \varepsilon/3$ at high density, with sound speed always below $c/\sqrt{3}$.

Let $m > 0$ be the neutron mass and $\hbar, c > 0$. For a Fermi momentum $p_F \ge 0$ put $x = p_F/(mc)$ and $t = 4\operatorname{arsinh} x$. The neutron number density is $n = x^3 m^3 c^3/(3\pi^2\hbar^3)$ (spin degeneracy $2$, all states with momentum below $p_F$ filled, no interactions). With

$$
K = \frac{m^4 c^5}{32\pi^2\hbar^3} = \frac{\pi m^4 c^5}{4h^3},
$$

the energy density, including rest-mass energy, and the pressure are

$$
\varepsilon(t) = K\big(\sinh t - t\big), \qquad p(t) = \frac{K}{3}\Big(\sinh t - 8\sinh\frac{t}{2} + 3t\Big).
$$

In terms of $x$ these read $\varepsilon = 4K\big[x(1+2x^2)\sqrt{1+x^2} - \operatorname{arsinh} x\big]$ and $p = \frac{4K}{3}\big[x(2x^2-3)\sqrt{1+x^2} + 3\operatorname{arsinh} x\big]$.

1. $\varepsilon$ and $p$ are smooth on $[0,\infty)$, vanish at $t = 0$, and $d\varepsilon/dt = 2K\sinh^2(t/2) > 0$, $dp/dt = \frac{2K}{3}\big(\cosh(t/2) - 1\big)^2 > 0$ for $t > 0$. Hence $p = P(\varepsilon)$ for a unique continuous, strictly increasing $P$ on $[0,\infty)$ with $P(0) = 0$.
2. The squared sound speed is $c_s^2/c^2 = dP/d\varepsilon = \frac13\tanh^2(t/4) = \frac{x^2}{3(1+x^2)}$, so $0 < dP/d\varepsilon < 1/3$ for $t > 0$, and $P(\varepsilon)/\varepsilon \to 1/3$ as $\varepsilon \to \infty$.
3. Zero-temperature consistency: $p = n\,d\varepsilon/dn - \varepsilon$, with $\varepsilon$ and $p$ regarded as functions of $n$.
4. Low density: as $x \to 0$, $\varepsilon = mc^2 n\,(1 + O(x^2))$ and $p = \frac{(3\pi^2)^{2/3}\hbar^2}{5m} n^{5/3}(1 + O(x^2))$, a polytrope of index $3/2$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Parts 1 and 2 follow from $\sinh t = 4x\sqrt{1+x^2}(1+2x^2)$ and $\sinh(t/2) = 2x\sqrt{1+x^2}$, writing $C = \cosh(t/2)$ so that $\cosh t - 4C + 3 = 2(C-1)^2$ and $\sinh^2(t/2) = C^2 - 1$, whence $dP/d\varepsilon = \frac13 (C-1)/(C+1) = \frac13\tanh^2(t/4)$. Part 4 is the Taylor expansion $\sinh t - t = t^3/6 + O(t^5)$ and $\sinh t - 8\sinh(t/2) + 3t = t^5/160 + O(t^7)$ with $t = 4x + O(x^3)$.

The model's assumptions are the point of the page: zero temperature, a pure neutron gas with no protons or electrons (no beta equilibrium), and no nuclear interaction. Modern equations of state for neutron-star matter add beta equilibrium and strong repulsive nucleon–nucleon interactions at a few times nuclear density, which stiffen the matter far beyond this gas; within one illustrative nuclear model the cited undergraduate treatment finds the maximum stellar mass rising from below one solar mass to about $2.3$ solar masses. The ideal gas remains the reference model for which the relativistic stellar-structure problem can be solved in closed form for the matter side.

## Sources

- J. R. Oppenheimer and G. M. Volkoff, "On Massive Neutron Cores", *Physical Review* 55 (1939), 374–381, abstract (the cold Fermi-gas model). [doi:10.1103/PhysRev.55.374](https://doi.org/10.1103/PhysRev.55.374)
- R. R. Silbar and S. Reddy, "Neutron stars for undergraduates", *American Journal of Physics* 72 (2004), 892–905, arXiv:nucl-th/0309041v2, Eqs. (10) and (14) (the Fermi-gas energy density and pressure in the variable $x$, written there for electrons; Section IV A substitutes the neutron mass and Section IV C uses $x = k_F/(m_n c)$) for parts 1 and 2, Eq. (13) ($p = n\,d\varepsilon/dn - \varepsilon$) for part 3, Eq. (38) (the non-relativistic polytrope $p = K\varepsilon^{5/3}$ with $K = \frac{\hbar^2}{15\pi^2 m_n}\big(\frac{3\pi^2 Z}{A m_n c^2}\big)^{5/3}$; with $Z/A = 1$ and $\varepsilon = m_n c^2 n$ this is part 4) for part 4, and Section VI D (pure neutron matter with nuclear interactions). [arXiv:nucl-th/0309041v2](https://arxiv.org/abs/nucl-th/0309041v2)
