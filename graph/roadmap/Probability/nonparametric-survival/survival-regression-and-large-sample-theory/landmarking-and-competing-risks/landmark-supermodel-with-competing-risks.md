# Landmark supermodel with competing risks

A landmark competing-risks supermodel specifies smooth landmark-dependent hazard regression across a finite grid of landmark times $s_1 < \dots < s_L$ to model dynamic conditional cumulative incidence probabilities over a sliding horizon $w$.

**Definition.** Let $(T, J)$ be a competing-risks time-to-event pair with cause $J \in \{1, \dots, K\}$ ($K \ge 2$) and covariate history $Z(s) \in \mathbb{R}^p$ adapted to $(\mathcal{F}_s)_{s \ge 0}$. Fix a prediction horizon $w > 0$ and a finite grid of landmark times $0 \le s_1 < s_2 < \dots < s_L$ with $\mathbb{P}(T > s_L) > 0$. For each landmark $s \in \{s_1, \dots, s_L\}$, the **dynamic conditional cumulative incidence function** for cause $1$ over $(s, s + w]$ is

$$F_1(s + w \mid s, Z(s)) := \mathbb{P}\bigl(T \le s + w,\, J = 1 \mid T > s,\, Z(s)\bigr).$$

Fix smooth basis functions $\{\phi_q\}_{q=1}^Q$ and $\{\psi_r\}_{r=1}^R$ on $[s_1, s_L]$, and set $\beta_1(s) = \sum_{q=1}^Q \gamma_{1q} \phi_q(s)$ and $\theta_1(s) = \sum_{r=1}^R \eta_{1r} \psi_r(s)$ subject to the baseline-identification constraint $\theta_1(s_1) = 0$. In the **landmark competing-risks supermodel** (Nicolaie–van Houwelingen–de Witte–Putter), the working cause-1 hazard on $t \in (s, s + w]$ given $T > s$ and $Z(s)$ is parameterized smoothly across landmarks as

$$\lambda_1(t \mid Z(s), s) = \lambda_{10}(t)\,\exp\bigl(\beta_1(s)^\mathsf{T} Z(s) + \theta_1(s)\bigr),$$

where $\lambda_1$ denotes either the cause-specific hazard (paired with analogous models for causes $j = 2, \dots, K$) or the landmark subdistribution hazard $\tilde{\lambda}_1$. Under the subdistribution-hazard specification, the induced dynamic cumulative incidence is

$$F_1(s + w \mid s, Z(s)) = 1 - \exp\Bigl(-\int_s^{s+w} \tilde{\lambda}_1(u \mid Z(s), s)\,du\Bigr).$$

## Remarks

In estimation, the $L$ landmark risk sets $\{i : T_i > s_\ell\}$ (administratively censored at $s_\ell + w$) are stacked into a single pseudo-partial likelihood across $\ell = 1, \dots, L$ with cluster-robust sandwich variance estimation to account for subjects appearing at multiple landmarks.

## Depends on

- [Landmark conditional survival and dynamic prediction](landmark-conditional-survival-and-dynamic-prediction.md)
- [Cause-specific versus subdistribution hazard identity](cause-specific-versus-subdistribution-hazard-relation.md)
- [Cumulative incidence](../../competing-risks/cumulative-incidence.md)

## Proof depends on

None.

## Sources

- M. A. Nicolaie, H. C. van Houwelingen, T. M. de Witte, and H. Putter, "Dynamic prediction by landmarking in competing risks", *Statistics in Medicine* 32(12) (2013), 2031–2047, Section 2 (landmark competing-risks supermodel), <https://doi.org/10.1002/sim.5665>.
- H. C. van Houwelingen and H. Putter, *Dynamic Prediction in Clinical Survival Analysis*, Chapman & Hall/CRC (2012), Chapter 8, <https://doi.org/10.1201/b11311>.
