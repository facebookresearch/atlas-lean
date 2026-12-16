# Joule–Thomson throttling coefficient and inversion criterion

In steady isenthalpic throttling ($dH = 0$) of a $C^2$ simple fluid with $C_P > 0$, the Joule–Thomson coefficient $(\partial T/\partial P)_H$ equals $(V/C_P)(T\alpha_P - 1)$, so throttling cools the fluid iff $T\alpha_P > 1$ and vanishes identically for an ideal gas.

**Theorem.** Consider a $C^2$ simple compressible fluid at fixed $N > 0$ with $T > 0$, $V > 0$, $C_P = T(\partial S/\partial T)_P > 0$, and thermal expansivity $\alpha_P = \frac{1}{V}(\partial V/\partial T)_P$. Along an isenthalpic throttling expansion ($H(T, P) = \mathrm{const}$, so $dH = T\,dS + V\,dP = 0$), the **Joule–Thomson coefficient** $\mu_{\mathrm{JT}} := (\partial T/\partial P)_H$ satisfies

$$
\mu_{\mathrm{JT}} = \left(\frac{\partial T}{\partial P}\right)_H = \frac{1}{C_P}\left[T\left(\frac{\partial V}{\partial T}\right)_P - V\right] = \frac{V}{C_P}\big(T\alpha_P - 1\big).
$$

Consequently:

**1. Inversion criterion.** Under a pressure drop ($dP < 0$), the fluid cools ($dT < 0$, $\mu_{\mathrm{JT}} > 0$) if and only if $T\alpha_P > 1$, warms ($dT > 0$, $\mu_{\mathrm{JT}} < 0$) if and only if $T\alpha_P < 1$, and lies on the **Joule–Thomson inversion curve** where $T\alpha_P = 1$.

**2. Ideal-gas vanishing.** For any ideal gas obeying $PV = nRT$, $T\alpha_P = T(nR/P)/V = 1$, so $\mu_{\mathrm{JT}} \equiv 0$ identically: throttling cools or warms a real gas solely through intermolecular interactions.

## Context

Thermodynamic principle governing cryogenic gas liquefaction (Linde–Hampson process) and distinguishing ideal-gas behavior from real non-ideal equations of state such as van der Waals fluids.

## Depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)
- [Open first law with kinetic and potential energy](../thermodynamic-systems-and-cycles/open-first-law-with-kinetic-and-potential-energy.md)

## Proof depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)

## Expansion

Expand $dH = T\,dS + V\,dP$ in $(T, P)$ coordinates using $dS = (\partial S/\partial T)_P\,dT + (\partial S/\partial P)_T\,dP$. Substitute $(\partial S/\partial P)_T = -(\partial V/\partial T)_P$ from the fourth Maxwell relation to obtain $dH = C_P\,dT + (V - T(\partial V/\partial T)_P)\,dP$. Setting $dH = 0$ and dividing by $C_P > 0$ yields $(\partial T/\partial P)_H = \frac{V}{C_P}(T\alpha_P - 1)$.

## Sources

- J. P. Joule and W. Thomson, "On the Thermal Effects of Fluids in Motion", *Philosophical Transactions of the Royal Society of London* 143, 357–365 (1853), [doi.org](https://doi.org/10.1098/rstl.1853.0014).
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Section 6.3, pp. 160–163, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
