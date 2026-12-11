# Ehrenfest relations for continuous second-order phase transitions

Across a smooth coexistence boundary $P(T)$ where molar entropy $s$ and volume $v$ are continuous ($\Delta s = \Delta v = 0$) while $c_P, \alpha_P, \kappa_T$ jump discontinuously, differentiating $\Delta s = 0$ and $\Delta v = 0$ yields the two Ehrenfest relations for $dP/dT$ and the Prigogine–Defay identity $\Delta c_P\Delta\kappa_T = Tv(\Delta\alpha_P)^2$.

**Theorem (Ehrenfest).** Let $g_1(T, P)$ and $g_2(T, P)$ be $C^2$ molar Gibbs free energies of two phases meeting along a $C^1$ phase-transition curve $P = P(T)$ ($T > 0$, $v > 0$) across which the first derivatives of $g$ are continuous (a **second-order transition** in the Ehrenfest sense):

$$
\Delta s(T, P(T)) := s_2 - s_1 = 0, \qquad \Delta v(T, P(T)) := v_2 - v_1 = 0,
$$

while the second-derivative response jumps $\Delta c_P = c_{P,2} - c_{P,1}$, $\Delta\alpha_P = \alpha_{P,2} - \alpha_{P,1}$, and $\Delta\kappa_T = \kappa_{T,2} - \kappa_{T,1}$ are finite along $P(T)$.

**1. Ehrenfest slope relations.** Differentiating $\Delta s = 0$ and $\Delta v = 0$ along $P(T)$ yields

$$
\Delta c_P - T v\,\Delta\alpha_P\,\frac{dP}{dT} = 0, \qquad \Delta\alpha_P - \Delta\kappa_T\,\frac{dP}{dT} = 0.
$$

Hence whenever $\Delta\alpha_P \ne 0$ and $\Delta\kappa_T \ne 0$, the transition slope satisfies the **Ehrenfest relations**:

$$
\frac{dP}{dT} = \frac{\Delta c_P}{T v\,\Delta\alpha_P} = \frac{\Delta\alpha_P}{\Delta\kappa_T}.
$$

**2. Prigogine–Defay identity.** Eliminating $dP/dT$ between the two equations yields the exact identity $\Delta c_P\,\Delta\kappa_T = T v\,(\Delta\alpha_P)^2$ (Prigogine–Defay ratio $\Pi = \frac{\Delta c_P\,\Delta\kappa_T}{T v(\Delta\alpha_P)^2} = 1$ for a single-order-parameter mean-field second-order transition such as zero-field BCS superconductivity).

## Context

Second-order counterpart to the Clapeyron equation when $\Delta s = \Delta v = 0$ makes $\Delta s/\Delta v$ indeterminate ($0/0$). Applies to mean-field continuous transitions with finite jumps (such as the superconducting transition at $B = 0$), whereas non-classical critical points with diverging $c_P$ require Pippard's generalized scaling relations.

## Depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)
- [Clapeyron relation](../../../EarthScience/not-yet-classified/phase-equilibrium/clapeyron-dp-d-t.md)

## Proof depends on

- [Maxwell relations for a simple compressible thermodynamic system](../macroscopic-second-law-and-potentials/maxwell-relations-from-thermodynamic-potentials.md)

## Expansion

Differentiating $\Delta s(T, P(T)) = 0$ with respect to $T$ by the chain rule gives $\Delta c_P/T - v\Delta\alpha_P(dP/dT) = 0$ via the Maxwell relation $(\partial s/\partial P)_T = -v\alpha_P$. Differentiating $v_2(T, P(T)) - v_1(T, P(T)) = 0$ gives $v\Delta\alpha_P - v\Delta\kappa_T(dP/dT) = 0$; dividing by $v > 0$ gives the second relation.

## Sources

- P. Ehrenfest, "Phasenumwandlungen im üblichen und erweiterten Sinn, classifiziert nach den entsprechenden Singularitäten des thermodynamischen Potentiales", *Proceedings of the Koninklijke Akademie van Wetenschappen te Amsterdam* 36, 153–157 (1933).
- C. J. Adkins, *Equilibrium Thermodynamics*, 3rd ed. (Cambridge University Press, 1983), Section 10.6, [doi.org](https://doi.org/10.1017/CBO9781139167703).
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Section 10.3, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
