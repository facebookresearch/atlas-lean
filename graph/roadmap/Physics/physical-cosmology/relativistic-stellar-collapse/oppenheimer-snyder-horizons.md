# Event horizon of Oppenheimer–Snyder collapse

In Oppenheimer–Snyder collapse the event horizon is a null hypersurface that forms at the centre of the dust while the surface is still at areal radius $9M/2$, and grows to meet the surface exactly when it reaches $2M$. The apparent horizon instead appears at the surface at that moment and moves inward.

Use [the Oppenheimer–Snyder model](oppenheimer-snyder-dust-collapse.md) with mass $M > 0$, comoving radius $R_b$, scale factor $a(\tau) = (1 - \tau/\tau_c)^{2/3}$ on $\tau < \tau_c$, and the surface crossing time $\tau_H$ of [the surface-clock page](oppenheimer-snyder-surface-clocks.md); $G = c = 1$. Inside the dust put $\eta(\tau) = \int_0^\tau d\sigma/a(\sigma) = 3\tau_c\big(1 - (1 - \tau/\tau_c)^{1/3}\big)$, so radial light rays satisfy $dR = \pm d\eta$, and put $\eta_0 = \eta(\tau_H) - R_b$ and $\tau_0 = \eta^{-1}(\eta_0)$. Let $\mathscr I^+$ be future null infinity of the asymptotically flat end and $\mathcal H = \partial J^-(\mathscr I^+)$ the event horizon of the glued spacetime.

1. **Event horizon.** $\mathcal H$ is the union of the future horizon $U = 0$ of the exterior, for events at or after the surface's crossing, and the interior outgoing light cone $\{R = \eta(\tau) - \eta_0,\ \tau_0 \le \tau \le \tau_H\}$ from the centre. It forms at the centre at $\tau_0$, when the surface has areal radius $r_b(\tau_0) = 9M/2$, equivalently $\tau_c - \tau_0 = 9M/2$; inside the dust its areal radius $a(\tau)\big(\eta(\tau) - \eta_0\big)$ increases strictly from $0$ to $2M$.
2. **Last signals.** A dust shell of comoving radius $R \le R_b$ crosses $\mathcal H$ at $\tau_{\mathcal H}(R) = \eta^{-1}(\eta_0 + R)$; radially outgoing light it emits before $\tau_{\mathcal H}(R)$ reaches $\mathscr I^+$, and no light it emits at or after $\tau_{\mathcal H}(R)$ does. For the surface, $\tau_{\mathcal H}(R_b) = \tau_H$.

The interior light cone of part 1 is the light ray of [the interior light-ray page](oppenheimer-snyder-interior-light-ray-to-the-surface-crossing.md), and the apparent horizon is described on [the apparent-horizon page](oppenheimer-snyder-apparent-horizon.md).

The last escaping radial ray is defined causally, not by a divergence of any chosen interior time coordinate.

## Depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Comoving and Schwarzschild clocks on the Oppenheimer–Snyder surface](oppenheimer-snyder-surface-clocks.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)
- [Interior light ray to the Oppenheimer–Snyder surface crossing](oppenheimer-snyder-interior-light-ray-to-the-surface-crossing.md)

## Proof depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Comoving and Schwarzschild clocks on the Oppenheimer–Snyder surface](oppenheimer-snyder-surface-clocks.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)
- [Interior light ray to the Oppenheimer–Snyder surface crossing](oppenheimer-snyder-interior-light-ray-to-the-surface-crossing.md)

## Expansion

1. Construct the conformal compactification of the glued spacetime and identify future null infinity $\mathscr I^+$ of its asymptotically flat end. Use the Kruskal–Szekeres exterior and conformal flatness of the dust interior to justify the matching in the Penrose diagram; the diagram in Kanai, Siino, and Hosoya, Section III C, Fig. 1, illustrates the result without providing that construction.
2. Establish the causal-past and achronal-boundary results at the $C^{1,1}$ regularity of the metric across the dust surface, where the density jumps. Define $J^-(\mathscr I^+)$ using the conformal completion and use the causal theory at this regularity to identify its boundary in the physical spacetime with the stated event horizon.
3. The [historical interior time transformation](oppenheimer-snyder-interior-time.md) and its [finite proper-time endpoint](interior-time-proper-time-limit.md) give the clock comparison. On strictly interior shells, this endpoint differs from the crossing time of the [interior light ray to the surface crossing](oppenheimer-snyder-interior-light-ray-to-the-surface-crossing.md). Identifying that ray with the causal boundary requires the first two steps, not a divergence of the historical time coordinate.

## Remarks

For $\tau_0 < \tau < \tau_H$ the event horizon already passes through the dust while no round sphere of the dust is trapped.

What the page deliberately does not state: that anything happens at $r = 0$ "at a finite Schwarzschild time", or that the event horizon is the surface's worldline. The dust density diverges as $\tau \to \tau_c$ along every comoving worldline, a statement in comoving time; whether the spacetime is geodesically incomplete there is the subject of the singularity theorems, a separate result.

Observational limit. An event horizon cannot be confirmed by observations made in finite time; very-long-baseline images of black-hole shadows and the absence of surface emission constrain compactness and are consistent with horizons, without measuring $\mathcal H$ itself.

## Sources

- J. R. Oppenheimer and H. Snyder, "On Continued Gravitational Contraction", *Physical Review* 56 (1939), 455–459, Section II (the pressure-free solution). [doi:10.1103/PhysRev.56.455](https://doi.org/10.1103/PhysRev.56.455)
- Y. Kanai, M. Siino and A. Hosoya, "Gravitational collapse in Painlevé–Gullstrand coordinates", *Progress of Theoretical Physics* 125 (2011), 1053–1065, arXiv:1008.0470v1, Section III C and Fig. 1 (event horizon $r = 3t + 3R(t)$ emerging from the centre at comoving time $9M/2$ before the end of collapse; apparent horizon $r = -3t/2$, with the trapped region $r > -3t/2$ outside it). [arXiv:1008.0470v1](https://arxiv.org/abs/1008.0470v1)
- M. Blau, [*Lecture Notes on General Relativity*](http://www.blau.itp.unibe.ch/newlecturesGR.pdf), University of Bern (version of 24 November 2026), §32.12, Eqs. (32.171)–(32.193): radial light rays in the dust, the apparent horizon $r_{\mathrm{ah}} = -3\tau/2$ with trapped spheres for $r > r_{\mathrm{ah}}$, the event horizon $r_{\mathrm{eh}} = 3\tau + 3R(\tau)$ starting at $\tau = -9m/2$, and both equal to $2m$ at $\tau = -4m/3$.
- The Event Horizon Telescope Collaboration, "First M87 Event Horizon Telescope Results. I. The Shadow of the Supermassive Black Hole", *The Astrophysical Journal Letters* 875 (2019), L1, arXiv:1906.11238v1. [doi:10.3847/2041-8213/ab0ec7](https://doi.org/10.3847/2041-8213/ab0ec7)
