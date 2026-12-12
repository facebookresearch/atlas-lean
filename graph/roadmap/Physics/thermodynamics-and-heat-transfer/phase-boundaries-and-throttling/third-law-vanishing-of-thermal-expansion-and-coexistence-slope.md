# Third-law vanishing of thermal expansion and phase-coexistence slope

Under the Nernst–Planck third-law postulate that isothermal entropy changes vanish as $T \to 0^+$, Maxwell's relations force the thermal expansivity $\alpha_P$, isochoric pressure coefficient $(\partial P/\partial T)_V$, and first-order coexistence slope $dP/dT$ (for $\Delta v \ne 0$) to vanish as $T \to 0^+$.

**Theorem.** Consider a $C^2$ equilibrium thermodynamic system satisfying the **Nernst–Planck third-law postulate** that isothermal entropy derivatives vanish at absolute zero:

$$
\lim_{T \to 0^+} \left(\frac{\partial S}{\partial P}\right)_T = 0, \qquad \lim_{T \to 0^+} \left(\frac{\partial S}{\partial V}\right)_T = 0,
$$

and that for two coexisting phases along a $C^1$ first-order boundary $P(T)$ extending to $T \to 0^+$, the molar entropy difference satisfies $\lim_{T \to 0^+} \Delta s(T) = 0$ while the molar volume difference stays bounded away from zero ($\liminf_{T\to 0^+} |\Delta v(T)| > 0$) and $V(T, P)$ stays bounded away from zero.

Then:

**1. Vanishing thermal expansion and isochoric tension coefficient.** By the third and fourth Maxwell relations,

$$
\lim_{T \to 0^+} \alpha_P(T) = \lim_{T \to 0^+} \frac{1}{V}\left(\frac{\partial V}{\partial T}\right)_P = 0, \qquad \lim_{T \to 0^+} \left(\frac{\partial P}{\partial T}\right)_V = 0.
$$

**2. Flat phase boundary at absolute zero.** By the Clapeyron relation $dP/dT = \Delta s / \Delta v$, the coexistence curve approaches $T = 0$ with horizontal tangent:

$$
\lim_{T \to 0^+} \frac{dP}{dT} = 0.
$$

## Context

Macroscopic experimental consequences of the third law of thermodynamics (verified by the flat melting curve of liquid helium near $T = 0$ and vanishing crystal thermal expansion). Analogously, in a magnetic system with $dG = -S\,dT - M\,dB$, the Nernst postulate $(\partial S/\partial B)_T \to 0$ implies $(\partial M/\partial T)_B \to 0$ as $T \to 0^+$.

## Depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)
- [Absolute entropy vanishes at absolute zero](../../../Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/absolute-entropy-zero.md)
- [Clapeyron relation](../../../EarthScience/not-yet-classified/phase-equilibrium/clapeyron-dp-d-t.md)

## Proof depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)
- [Clapeyron relation](../../../EarthScience/not-yet-classified/phase-equilibrium/clapeyron-dp-d-t.md)

## Expansion

Substitute $(\partial V/\partial T)_P = -(\partial S/\partial P)_T$ and $(\partial P/\partial T)_V = (\partial S/\partial V)_T$ from the Maxwell relations; since $V$ stays bounded below by a positive constant, $\alpha_P = -V^{-1}(\partial S/\partial P)_T \to 0$ and $(\partial P/\partial T)_V \to 0$. Dividing $\Delta s(T) \to 0$ by $\Delta v(T)$ with $|\Delta v(T)| \ge c > 0$ gives $dP/dT = \Delta s/\Delta v \to 0$.

## Sources

- W. Nernst, "Über die Berechnung chemischer Gleichgewichte aus thermischen Messungen", *Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen* (1906), pp. 1–40.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 11, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- C. J. Adkins, *Equilibrium Thermodynamics*, 3rd ed. (Cambridge University Press, 1983), Chapter 11, [doi.org](https://doi.org/10.1017/CBO9781139167703).
