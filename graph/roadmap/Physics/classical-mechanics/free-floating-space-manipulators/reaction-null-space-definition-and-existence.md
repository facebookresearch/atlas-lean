# Reaction null-space (RNS) of a redundant free-floating space manipulator

For a redundant free-floating space manipulator ($n > 3$) with reduced angular-momentum coupling matrix $\tilde H_{\omega m}(\theta) \in \mathbb{R}^{3 \times n}$, the Reaction Null-Space (RNS) is $\ker \tilde H_{\omega m}(\theta)$, parameterized by the orthogonal projector $P_{\mathrm{RNS}}(\theta) = I_n - \tilde H_{\omega m}^+ \tilde H_{\omega m}$ of dimension at least $n - 3$.

Consider a zero-momentum free-floating space manipulator in microgravity ($P_0 = 0$, $L_O = 0$) whose centroidal angular-momentum conservation law after barycentric translational reduction reads

$$
\tilde H_\omega(\theta)\,\omega_0^{(0)} + \tilde H_{\omega m}(\theta)\,\dot\theta = 0,
$$

where $\tilde H_\omega(\theta) \in \mathbb{R}^{3 \times 3}$ is symmetric positive definite and $\tilde H_{\omega m}(\theta) \in \mathbb{R}^{3 \times n}$ is the **centroidal angular-momentum coupling matrix**.

At any joint configuration $\theta \in \mathcal{Q}_m$, the **Reaction Null-Space (RNS)** (Yoshida–Nenchev) is the linear subspace of joint velocities producing zero angular-momentum transfer to the spacecraft base:

$$
\mathcal{N}_{\mathrm{RNS}}(\theta) = \ker \tilde H_{\omega m}(\theta) = \bigl\{\dot\theta \in \mathbb{R}^n : \tilde H_{\omega m}(\theta)\,\dot\theta = 0\bigr\} \subseteq \mathbb{R}^n.
$$

By the rank–nullity theorem, $\dim \mathcal{N}_{\mathrm{RNS}}(\theta) = n - \operatorname{rank}\tilde H_{\omega m}(\theta) \ge n - 3$. Hence whenever the manipulator has $n \ge 4$ joints (redundant with respect to the 3 base-attitude degrees of freedom), $\mathcal{N}_{\mathrm{RNS}}(\theta)$ is guaranteed to be nontrivial at every configuration $\theta \in \mathcal{Q}_m$.

Using the Moore–Penrose pseudoinverse $\tilde H_{\omega m}(\theta)^+ \in \mathbb{R}^{n \times 3}$ (equal to $\tilde H_{\omega m}^\top (\tilde H_{\omega m}\tilde H_{\omega m}^\top)^{-1}$ whenever $\operatorname{rank}\tilde H_{\omega m}(\theta) = 3$), the **reaction null-space orthogonal projector** is

$$
P_{\mathrm{RNS}}(\theta) = I_n - \tilde H_{\omega m}(\theta)^+ \tilde H_{\omega m}(\theta) \in \mathbb{R}^{n \times n},
$$

and every reactionless joint velocity takes the exact parametric form $\dot\theta = P_{\mathrm{RNS}}(\theta)\,\zeta$ for an arbitrary free velocity vector $\zeta \in \mathbb{R}^n$.

## Depends on

- [Operational-space dynamics and dynamically consistent null-space projection](../robot-dynamics-and-control/operational-space-dynamics-and-dynamically-consistent-null-space.md)
- [Holonomic center-of-mass conservation and barycentric reduction of a space manipulator](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)

## Proof depends on

- [Holonomic center-of-mass conservation and barycentric reduction of a space manipulator](holonomic-center-of-mass-conservation-and-barycentric-reduction.md)

## Sources

- D. N. Nenchev, K. Yoshida, P. Vichitkulsawat, and M. Uchiyama, *Reaction null-space control of flexible structure mounted manipulator systems*, IEEE Transactions on Robotics and Automation 15(6) (1999), 1011–1023, [doi:10.1109/70.817666](https://doi.org/10.1109/70.817666), Section II (Reaction null-space definition).
- K. Yoshida, K. Hashizume, and S. Abiko, *Zero reaction maneuver: flight validation with ETS-VII space robot and extension to kinematically redundant arm*, Proceedings of the 2001 IEEE International Conference on Robotics and Automation (ICRA), 441–446, [doi:10.1109/ROBOT.2001.932590](https://doi.org/10.1109/ROBOT.2001.932590), Section II.
