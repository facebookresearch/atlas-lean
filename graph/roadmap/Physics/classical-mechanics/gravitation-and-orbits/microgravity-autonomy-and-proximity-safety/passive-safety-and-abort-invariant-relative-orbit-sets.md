# Passive safety and abort-invariant relative orbit sets for microgravity proximity operations

A relative state $X \in \mathbb{R}^6$ is passively safe over horizon $T_{\mathrm{abort}} > 0$ with respect to a target keep-out region $\mathcal{K} \subset \mathbb{R}^3$ if the unforced free-drift Clohessy–Wiltshire trajectory $\Phi(t) X$ avoids $\mathcal{K}$ for all $t \in [0, T_{\mathrm{abort}}]$, and an all-time passively safe invariant set remains disjoint from $\mathcal{K}$ under $\Phi(t)$ for all $t \ge 0$.

Consider a chaser spacecraft near a target spacecraft with closed positional keep-out region $\mathcal{K} \subset \mathbb{R}^3$ (containing the target vehicle and safety margin) under Clohessy–Wiltshire free-drift dynamics $\Phi(t) = e^{A_{\mathrm{CW}} t}$ ($n > 0$). Let $\pi_r : \mathbb{R}^6 \to \mathbb{R}^3$ be the position projection $\pi_r(x, y, z, \dot x, \dot y, \dot z) = (x, y, z)$.

1. **Continuous-time finite-horizon passive safety.** Given an abort recovery horizon $T_{\mathrm{abort}} > 0$, a state $X \in \mathbb{R}^6$ is **$T_{\mathrm{abort}}$-passively safe** (zero-thrust abort safe) with respect to $\mathcal{K}$ if complete thruster failure at $t = 0$ produces a collision-free free-drift trajectory over $[0, T_{\mathrm{abort}}]$:

    $$
    \pi_r\bigl(\Phi(t) X\bigr) \notin \mathcal{K} \qquad \forall t \in [0, T_{\mathrm{abort}}].
    $$

    Its discrete-time sample-point counterpart over $M$ steps ($T_{\mathrm{abort}} = M\Delta t$) is $\mathcal{X}_{\mathrm{ps}}^{\mathrm{disc}}(M) = \bigcap_{j=0}^M \{X \in \mathbb{R}^6 : \pi_r(A_d^j X) \notin \mathcal{K}\}$, which checks clearance at the sample epochs $j\Delta t$.

2. **All-time passively safe invariant set.** A set $\mathcal{S}_{\mathrm{ps}} \subseteq \mathbb{R}^6$ is **all-time passively safe** if $\Phi(t)\mathcal{S}_{\mathrm{ps}} \subseteq \mathcal{S}_{\mathrm{ps}}$ and $\pi_r(\mathcal{S}_{\mathrm{ps}}) \cap \mathcal{K} = \emptyset$ for all $t \ge 0$.

## Depends on

- [Closed-form Clohessy–Wiltshire state-transition matrix](../relative-orbital-mechanics-and-rendezvous/clohessy-wiltshire-state-transition-matrix.md)
- [Natural Clohessy–Wiltshire relative orbit families and E/I-vector safety ellipses](../relative-orbital-mechanics-and-rendezvous/cw-natural-relative-orbit-families-and-safety-ellipses.md)
- [Discrete-time disturbed Clohessy–Wiltshire proximity-operations plant](discrete-time-disturbed-cw-proximity-operations-plant.md)

## Proof depends on

- [Natural Clohessy–Wiltshire relative orbit families and E/I-vector safety ellipses](../relative-orbital-mechanics-and-rendezvous/cw-natural-relative-orbit-families-and-safety-ellipses.md)

## Sources

- W. Fehse, *Automated Rendezvous and Docking of Spacecraft*, Cambridge University Press, 2003, [doi:10.1017/CBO9780511543388](https://doi.org/10.1017/CBO9780511543388), Section 4.4 (Passive trajectory safety and free-drift collision avoidance).
- L. Breger and J. P. How, *Safe trajectories for autonomous rendezvous of spacecraft*, Journal of Guidance, Control, and Dynamics 31(5) (2008), 1478–1489, [doi:10.2514/1.29590](https://doi.org/10.2514/1.29590), Section III (Passive abort constraints).
