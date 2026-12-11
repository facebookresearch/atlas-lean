# Clausius–Planck equation for latent-heat variation along a coexistence curve

Differentiating the molar latent heat $L(T) = T(s_2 - s_1)$ along a first-order phase-coexistence boundary $P(T)$ and combining the Clapeyron slope with Maxwell's relations yields the exact Clausius–Planck equation for $dL/dT$.

**Theorem (Clausius–Planck).** Let two single-component phases $1$ and $2$ with $C^2$ molar Gibbs free energies $g_1(T, P), g_2(T, P)$ coexist along a $C^1$ phase boundary $P = P(T)$ on an open temperature interval $I \subset (0, \infty)$ with nonzero molar volume jump $\Delta v = v_2 - v_1 \ne 0$ and molar latent heat $L(T) = T\Delta s(T) = T(s_2 - s_1)$, where $dP/dT = L/(T\Delta v)$ by the Clapeyron relation. Write $\Delta c_P = c_{P,2} - c_{P,1}$ and $\Delta(v\alpha_P) = v_2\alpha_{P,2} - v_1\alpha_{P,1}$ for the jumps in molar isobaric heat capacity and thermal-expansion derivative $(\partial v/\partial T)_P$.

**1. Exact Clausius–Planck identity.** For every $T \in I$,

$$
\frac{dL}{dT} - \frac{L}{T} = \Delta c_P - \frac{L}{\Delta v}\,\Delta(v\alpha_P).
$$

**2. Liquid–vapor ideal-gas regime.** When phase $2$ is modeled as an ideal vapor with $v_2 = RT/P \gg v_1$ (so $\Delta v \approx v_2$ and $\Delta(v\alpha_P) \approx R/P = v_2/T$), the second term on the right cancels $-L/T$ on the left, reducing the identity to Kirchhoff's approximate formula $dL/dT \approx \Delta c_P$ alongside the Clausius–Clapeyron vapor-pressure slope $d(\ln P)/dT \approx L/(RT^2)$.

## Context

Exact thermodynamic complement to the Clapeyron and integrated Clausius–Clapeyron equations, showing why latent heat $L(T)$ is not constant along a coexistence curve and quantifying the exact correction to $dL/dT = \Delta c_P$.

## Depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)
- [Clapeyron relation](../../../EarthScience/not-yet-classified/phase-equilibrium/clapeyron-dp-d-t.md)
- [Integrated Clausius-Clapeyron equation](../../../EarthScience/not-yet-classified/integrated-clausius-clapeyron/integrated-clausius-clapeyron.md)

## Proof depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)
- [Clapeyron relation](../../../EarthScience/not-yet-classified/phase-equilibrium/clapeyron-dp-d-t.md)

## Expansion

Differentiate $L(T) = T\Delta s(T, P(T))$ along the coexistence curve:

$$
\frac{dL}{dT} = \Delta s + T\left(\Delta\!\left(\frac{\partial s}{\partial T}\right)_P + \Delta\!\left(\frac{\partial s}{\partial P}\right)_T \frac{dP}{dT}\right).
$$

Substituting $\Delta s = L/T$, $T\Delta(\partial s/\partial T)_P = \Delta c_P$, the Maxwell relation $(\partial s/\partial P)_T = -v\alpha_P$, and $dP/dT = L/(T\Delta v)$ yields the Clausius–Planck identity.

## Sources

- M. Planck, *Treatise on Thermodynamics*, 3rd English ed. (Longmans, Green, 1927; Dover, 1945), Part III, Section 174.
- C. J. Adkins, *Equilibrium Thermodynamics*, 3rd ed. (Cambridge University Press, 1983), Section 10.3, [doi.org](https://doi.org/10.1017/CBO9781139167703).
- A. B. Pippard, *Elements of Classical Thermodynamics* (Cambridge University Press, 1957), Chapter 8.
