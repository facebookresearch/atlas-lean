# Nonconvex minimum-fuel powered descent guidance problem

The minimum-fuel powered descent guidance (PDG) problem maximizes final spacecraft mass subject to variable-mass translational dynamics, a nonconvex lower-bounded thrust annulus $0 < \rho_1 \le \|T(t)\|_2 \le \rho_2$, thrust-pointing cone, glide-slope cone, and dry-mass floor.

Consider a powered descent vehicle landing on a planetary surface (or executing a rendezvous terminal burn) in a uniform gravitational field $g \in \mathbb{R}^3$ over a fixed horizon $[0, t_f]$ ($t_f > 0$). Let $r(t) \in \mathbb{R}^3$, $v(t) \in \mathbb{R}^3$, and $m(t) > 0$ denote position, velocity, and spacecraft mass, and let $T(t) \in \mathbb{R}^3$ be the net thrust vector with constant mass-depletion rate $\alpha > 0$ ($\alpha = (I_{\mathrm{sp}} g_0 \cos\phi_{\mathrm{cant}})^{-1}$).

The **nonconvex minimum-fuel powered descent guidance problem** maximizes final mass $m(t_f)$ (equivalently minimizes propellant consumption $m_0 - m(t_f)$) subject to:

1. **Variable-mass translational dynamics** a.e. on $[0, t_f]$:

$$
\dot r(t) = v(t), \qquad \dot v(t) = g + \frac{T(t)}{m(t)}, \qquad \dot m(t) = -\alpha \|T(t)\|_2.
$$

2. **Nonconvex lower- and upper-bounded thrust annulus** (throttling engine limits $0 < \rho_1 \le \rho_2$) and **thrust-pointing cone** ($\hat n \in S^2$, $\theta_{\max} \in (0, \pi]$):

$$
0 < \rho_1 \le \|T(t)\|_2 \le \rho_2, \qquad \hat n^\top T(t) \ge \|T(t)\|_2 \cos\theta_{\max}.
$$

3. **Convex state constraints** (glide-slope cone of angle $\gamma_{\mathrm{gs}} \in (0, \pi/2)$ with vertical unit vector $e_1 = (1, 0, 0)^\top$, horizontal projection $E = [e_2^\top;\; e_3^\top] \in \mathbb{R}^{2\times 3}$, and slope vector $c = e_1 / \tan\gamma_{\mathrm{gs}}$; maximum speed $v_{\max} > 0$; dry-mass floor $0 < m_{\mathrm{dry}} \le m_0$):

$$
\|E(r(t) - r_f)\|_2 \le c^\top (r(t) - r_f), \qquad \|v(t)\|_2 \le v_{\max}, \qquad m(t) \ge m_{\mathrm{dry}},
$$

together with boundary conditions $r(0) = r_0$, $v(0) = v_0$, $m(0) = m_0$, $r(t_f) = r_f$, $v(t_f) = v_f$.

The lower thrust bound $\|T(t)\|_2 \ge \rho_1 > 0$ (required because throttled liquid engines cannot safely shut down and restart during terminal descent) makes the admissible thrust set nonconvex, and the ratio $T(t)/m(t)$ couples control and mass nonlinearly.

## Depends on

- [Delta-v cost of a sequence of burns](../mission-resource-ledgers-and-burn-costs/burn-cost.md)
- [Fuel consumption follows the delta-v cost, not the net change](../mission-resource-ledgers-and-burn-costs/fuel-burn-cost.md)

## Proof depends on

- [Delta-v cost of a sequence of burns](../mission-resource-ledgers-and-burn-costs/burn-cost.md)

## Sources

- B. Açıkmeşe and S. R. Ploen, *Convex programming approach to powered descent guidance for Mars landing*, Journal of Guidance, Control, and Dynamics 30(5) (2007), 1353–1366, [doi:10.2514/1.27553](https://doi.org/10.2514/1.27553), Section II (Problem formulation).
- L. Blackmore, B. Açıkmeşe, and D. P. Scharf, *Minimum-landing-error powered-descent guidance for Mars landing using convex optimization*, Journal of Guidance, Control, and Dynamics 33(4) (2010), 1161–1171, [doi:10.2514/1.47202](https://doi.org/10.2514/1.47202), Section II.
