# Fjørtoft dual-cascade direction for four-wave turbulence

Simultaneous conservation of total wave action and wave energy in a four-wave system with strictly increasing radial frequency bounds the ultraviolet action sink and infrared energy sink, forcing direct energy and inverse wave-action cascades in wide inertial ranges.

**Theorem.** Let $\omega : (0, \infty) \to (0, \infty)$ be strictly increasing with $\lim_{k \to 0^+} \omega(k) = 0$ and $\lim_{k \to +\infty} \omega(k) = +\infty$. Consider a forced-dissipative steady state of a four-wave system in which wave action is injected at rate $Q_f > 0$ (hence energy at rate $P_f = \omega(k_f) Q_f$) in a narrow shell around $k_f > 0$, and removed exclusively in an infrared sink $k \le k_- < k_f$ at action rate $Q_- \ge 0$ and energy rate $0 \le P_- \le \omega(k_-) Q_-$ and an ultraviolet sink $k \ge k_+ > k_f$ at action rate $Q_+ \ge 0$ and energy rate $P_+ \ge \omega(k_+) Q_+$. Suppose steady-state balance holds:

$$
Q_- + Q_+ = Q_f, \qquad P_- + P_+ = P_f = \omega(k_f) Q_f.
$$

Then:

1. **General sink-region inequalities:**

    $$
    \frac{Q_+}{Q_f} \le \frac{\omega(k_f)}{\omega(k_+)}, \qquad \frac{P_-}{P_f} \le \frac{\omega(k_-)}{\omega(k_f)}.
    $$

2. **Monochromatic-sink equalities:** If dissipation acts purely at the single shells $k_-$ and $k_+$ ($P_- = \omega(k_-) Q_-$ and $P_+ = \omega(k_+) Q_+$), then

    $$
    \frac{Q_+}{Q_f} = \frac{\omega(k_f) - \omega(k_-)}{\omega(k_+) - \omega(k_-)}, \qquad \frac{P_-}{P_f} = \frac{\omega(k_-)}{\omega(k_f)} \cdot \frac{\omega(k_+) - \omega(k_f)}{\omega(k_+) - \omega(k_-)}.
    $$

In either setting, in the wide inertial-range limit $\omega(k_-) / \omega(k_f) \to 0$ and $\omega(k_f) / \omega(k_+) \to 0$, one has $Q_- / Q_f \to 1$ and $P_+ / P_f \to 1$: wave action cascades inversely to low wavenumbers while energy cascades directly to high wavenumbers.

## Depends on

- [Conservation laws and H-theorem for kinetic wave equations](wave-kinetic-conservation-and-entropy-production.md)

## Proof depends on

- [Conservation laws and H-theorem for kinetic wave equations](wave-kinetic-conservation-and-entropy-production.md)

## Sources

- S. Nazarenko, *Wave Turbulence*, Lecture Notes in Physics 825, Springer-Verlag (2011), Chapter 8 (Conserved Quantities in Wave Turbulence and their Cascades), pp. 119–132, [DOI:10.1007/978-3-642-15942-8](https://doi.org/10.1007/978-3-642-15942-8).
- A. Alexakis and L. Biferale, *Cascades and transitions in turbulent flows*, Phys. Rep. 767–769 (2018), 1–101, Sections 3.2.1 and 3.5, [DOI:10.1016/j.physrep.2018.08.001](https://doi.org/10.1016/j.physrep.2018.08.001) (author copy: [arXiv:1808.06186](https://arxiv.org/abs/1808.06186)).
