# Maxwell relations for a simple compressible thermodynamic system

Applying Schwarz's symmetry of mixed second partial derivatives to the four $C^2$ thermodynamic potentials $U(S, V)$, $H(S, P)$, $F(T, V)$, and $G(T, P)$ at fixed particle number $N$ yields the four classical Maxwell relations connecting entropy derivatives to mechanical equation-of-state derivatives.

**Theorem (Maxwell relations).** Fix particle number $N > 0$ in a simple compressible thermodynamic system whose Legendre-transform potentials $U(S, V)$, $H(S, P)$, $F(T, V)$, and $G(T, P)$ are $C^2$ on their respective open state domains and obey the exact first-order differentials

$$
dU = T\,dS - P\,dV, \quad dH = T\,dS + V\,dP, \quad dF = -S\,dT - P\,dV, \quad dG = -S\,dT + V\,dP.
$$

Then equality of mixed second partial derivatives yields the four **Maxwell relations**:

$$
\left(\frac{\partial T}{\partial V}\right)_S = -\left(\frac{\partial P}{\partial S}\right)_V, \qquad \left(\frac{\partial T}{\partial P}\right)_S = \left(\frac{\partial V}{\partial S}\right)_P,
$$

$$
\left(\frac{\partial S}{\partial V}\right)_T = \left(\frac{\partial P}{\partial T}\right)_V, \qquad \left(\frac{\partial S}{\partial P}\right)_T = -\left(\frac{\partial V}{\partial T}\right)_P.
$$

In particular, the last two relations express isothermal entropy variations $(\partial S/\partial V)_T$ and $(\partial S/\partial P)_T$ solely in terms of directly measurable pressure–volume–temperature derivatives.

## Context

Workhorse identities of macroscopic thermodynamics enabling the derivation of Mayer's $C_P - C_V$ identity, the Joule–Thomson inversion criterion, and third-law limits of thermal expansion.

## Depends on

- [Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy](legendre-thermodynamic-potentials-helmholtz-enthalpy-gibbs.md)

## Proof depends on

- [Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy](legendre-thermodynamic-potentials-helmholtz-enthalpy-gibbs.md)

## Expansion

For each $C^2$ potential $\Phi(x, y)$ with $d\Phi = a\,dx + b\,dy$, Schwarz's theorem (Clairaut's symmetry of mixed second partial derivatives) gives $\partial_y a = \partial_x b$ from $\partial_y\partial_x\Phi = \partial_x\partial_y\Phi$. Applying this in turn to $(U, S, V)$, $(H, S, P)$, $(F, T, V)$, and $(G, T, P)$ gives the four relations with their exact signs.

## Sources

- J. C. Maxwell, *Theory of Heat* (Longmans, Green, and Co., 1871), Chapter IX, pp. 165–169.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 7, Section 7.2, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- E. Fermi, *Thermodynamics* (Prentice-Hall, 1937; Dover, 1956), Chapter 5, pp. 82–85.
