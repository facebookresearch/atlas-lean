# Equivalence of the Kelvin–Planck and Clausius statements of the second law

In macroscopic thermodynamics with reversible heat reservoirs and cyclic devices obeying the first law, the impossibility of a single-reservoir work-producing cycle (Kelvin–Planck) is logically equivalent to the impossibility of a cycle whose sole effect transfers heat from a colder to a hotter reservoir (Clausius).

**Theorem.** Consider macroscopic cyclic thermodynamic devices coupled to thermal reservoirs at positive absolute temperatures $0 < T_C < T_H$ and a mechanical work reservoir, where every cycle obeys the first law ($W = \sum_i Q_i$ for net heat $Q_i$ absorbed from reservoir $i$ and net work $W$ delivered), and suppose reversible Carnot cycles exist between any pair of reservoirs with $0 < T_C < T_H$ scalable to match any prescribed positive heat exchange $Q_C > 0$ or work input $W > 0$ (absorbing $Q_H > Q_C$, rejecting $Q_C$, delivering $W = Q_H - Q_C > 0$, and operable in reverse as a refrigerator). Every reservoir has positive absolute temperature, and at least two have different temperatures. Any two admissible cycles can be composed into an admissible cycle whose heat exchange at each reservoir and whose delivered work are the respective sums.

Define the two axioms:

- **Kelvin–Planck statement (KP):** No cyclic device has as its sole effect the absorption of strictly positive heat $Q > 0$ from a single reservoir and its complete conversion into positive work $W = Q > 0$.
- **Clausius statement (C):** No cyclic device has as its sole effect the extraction of strictly positive heat $Q_C > 0$ from a colder reservoir at $T_C$ and delivery of the same heat $Q_H = Q_C > 0$ to a hotter reservoir at $T_H > T_C$ with zero net work ($W = 0$).

Then **(KP) holds if and only if (C) holds.**

## Expansion

($\neg\mathrm{KP} \implies \neg\mathrm{C}$): Suppose a cycle extracts $Q > 0$ from $T_C$ and produces $W = Q$ work. Feed that work $W$ into a reversed Carnot refrigerator running between $T_C$ and $T_H$, which extracts $Q'_C > 0$ from $T_C$ and delivers $Q'_H = Q'_C + W > 0$ to $T_H$; the composite cycle performs zero net work and transfers net heat $Q'_C + Q = Q'_H > 0$ solely from $T_C$ to $T_H$, violating (C). ($\neg\mathrm{C} \implies \neg\mathrm{KP}$): Suppose a cycle transfers $Q_C > 0$ from $T_C$ to $T_H$ with zero work. Couple it to a Carnot engine absorbing $Q_H > Q_C$ from $T_H$, rejecting $Q_C$ to $T_C$, and delivering work $W = Q_H - Q_C > 0$; the cold reservoir has zero net exchange while the composite cycle extracts $Q_H - Q_C > 0$ solely from $T_H$ and converts it wholly into work, violating (KP).

Statement prerequisites:

- [Carnot efficiency of a reversible engine](../../../Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/carnot-efficiency.md)
- [Engine efficiency is at most the Carnot efficiency](../../../Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/engine-efficiency-le-carnot-efficiency.md)

Proof prerequisites:

- [Carnot efficiency of a reversible engine](../../../Chemistry/chemical-thermodynamics/entropy-heat-engines-and-the-third-law/carnot-efficiency.md)

## Sources

- R. Clausius, "Über eine veränderte Form des zweiten Hauptsatzes der mechanischen Wärmetheorie", *Annalen der Physik* 169, 481–506 (1854), [doi.org](https://doi.org/10.1002/andp.18541691202).
- E. Fermi, *Thermodynamics* (Prentice-Hall, 1937; Dover, 1956), Chapter 3, pp. 30–34.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 4, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
