# Interior light ray to the Oppenheimer–Snyder surface crossing

Inside Oppenheimer–Snyder dust, the outgoing radial light ray that reaches the surface exactly when the surface crosses areal radius $2M$ leaves the centre $9M/2$ of comoving time before the end of collapse, and its areal radius grows from $0$ to $2M$.

Use [the Oppenheimer–Snyder model](oppenheimer-snyder-dust-collapse.md) with mass $M > 0$, comoving radius $R_b$, scale factor $a(\tau) = (1 - \tau/\tau_c)^{2/3}$ on $\tau < \tau_c$, and the surface crossing time $\tau_H$ of [the surface-clock page](oppenheimer-snyder-surface-clocks.md); $G = c = 1$. Inside the dust put $\eta(\tau) = \int_0^\tau d\sigma/a(\sigma) = 3\tau_c\big(1 - (1 - \tau/\tau_c)^{1/3}\big)$, so radial light rays satisfy $dR = \pm d\eta$, and put $\eta_0 = \eta(\tau_H) - R_b$ and $\tau_0 = \eta^{-1}(\eta_0)$.

1. The curve $\{R = \eta(\tau) - \eta_0,\ \tau_0 \le \tau \le \tau_H\}$ is an outgoing radial light ray in the dust. It leaves the centre $R = 0$ at $\tau_0$ and reaches the surface $R = R_b$ at $\tau_H$.
2. $\tau_c - \tau_0 = 9M/2$; equivalently, the surface has areal radius $r_b(\tau_0) = 9M/2$ at $\tau_0$.
3. The areal radius $a(\tau)\big(\eta(\tau) - \eta_0\big)$ of the ray increases strictly from $0$ at $\tau_0$ to $2M$ at $\tau_H$.

## Depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Comoving and Schwarzschild clocks on the Oppenheimer–Snyder surface](oppenheimer-snyder-surface-clocks.md)

## Proof depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Comoving and Schwarzschild clocks on the Oppenheimer–Snyder surface](oppenheimer-snyder-surface-clocks.md)

## Remarks

The computations are short once the global objects exist: with $s = (1 - \tau/\tau_c)^{1/3}$, $a = s^2$ and $\eta = 3\tau_c(1 - s)$, the ray reaching the surface at $s_H = (2M/R_b)^{1/2}$ left the centre at $s_0 = \frac32 s_H$, so $r_b(\tau_0) = \frac94 R_b s_H^2 = 9M/2$.

In the notation of Blau, §32.12, with $\tau$ shifted so that collapse ends at $0$, these are the surface $R(\tau) = (9M/2)^{1/3}(-\tau)^{2/3}$, the apparent horizon $r_{\mathrm{ah}} = -3\tau/2$ and the event horizon $r_{\mathrm{eh}} = 3\tau + 3R(\tau)$, which starts at the centre at $\tau = -9M/2$ (his Eqs. (32.187) and (32.190)).

## Sources

- Y. Kanai, M. Siino and A. Hosoya, "Gravitational collapse in Painlevé–Gullstrand coordinates", *Progress of Theoretical Physics* 125 (2011), 1053–1065, arXiv:1008.0470v1, Section III C and Fig. 1: in the dust, with comoving time shifted so that collapse ends at $t = 0$, the curve $r = 3t + 3R(t)$ leaves the centre at $t = -9M/2$, its radius grows until it equals the surface radius, and the two meet at $t = -4M/3$ at radius $2M$. [arXiv:1008.0470v1](https://arxiv.org/abs/1008.0470v1)
- M. Blau, [*Lecture Notes on General Relativity*](http://www.blau.itp.unibe.ch/newlecturesGR.pdf), University of Bern (version of 24 November 2026), §32.12, Eqs. (32.171)–(32.193).
