# Closed-form Clohessy–Wiltshire state-transition matrix

For any mean motion $n > 0$, the unforced Clohessy–Wiltshire equations admit an explicit closed-form $6\times 6$ state-transition matrix $\Phi(t)$ mapping initial LVLH relative position and velocity $X(0) \in \mathbb{R}^6$ to $X(t) = \Phi(t) X(0)$ for all $t \in \mathbb{R}$.

Let $n > 0$ and write the unforced Clohessy–Wiltshire system ($a = 0$) in first-order state-space form $\dot X = A_{\mathrm{CW}} X$ for $X = (x, y, z, \dot x, \dot y, \dot z)^\top \in \mathbb{R}^6$. Write $C = \cos(nt)$ and $S = \sin(nt)$.

**Theorem (Closed-form CW state-transition matrix).** For every initial state $X(0) = (x_0, y_0, z_0, \dot x_0, \dot y_0, \dot z_0)^\top \in \mathbb{R}^6$ and all $t \in \mathbb{R}$, the unique solution of the unforced Clohessy–Wiltshire initial-value problem is $X(t) = \Phi(t)\,X(0)$, where the $6 \times 6$ state-transition matrix $\Phi(t) = \begin{pmatrix}\Phi_{rr}(t) & \Phi_{rv}(t) \\ \Phi_{vr}(t) & \Phi_{vv}(t)\end{pmatrix}$ has $3 \times 3$ blocks

$$
\Phi_{rr}(t) = \begin{pmatrix} 4 - 3C & 0 & 0 \\ 6(S - nt) & 1 & 0 \\ 0 & 0 & C \end{pmatrix}, \qquad
\Phi_{rv}(t) = \begin{pmatrix} \dfrac{S}{n} & \dfrac{2(1 - C)}{n} & 0 \\[6pt] -\dfrac{2(1 - C)}{n} & \dfrac{4S - 3nt}{n} & 0 \\[6pt] 0 & 0 & \dfrac{S}{n} \end{pmatrix},
$$

$$
\Phi_{vr}(t) = \begin{pmatrix} 3nS & 0 & 0 \\ -6n(1 - C) & 0 & 0 \\ 0 & 0 & -nS \end{pmatrix}, \qquad
\Phi_{vv}(t) = \begin{pmatrix} C & 2S & 0 \\ -2S & 4C - 3 & 0 \\ 0 & 0 & C \end{pmatrix}.
$$

## Depends on

- [Clohessy–Wiltshire (Hill) linearized relative orbital equations](clohessy-wiltshire-linearized-relative-equations.md)

## Proof depends on

- [Clohessy–Wiltshire (Hill) linearized relative orbital equations](clohessy-wiltshire-linearized-relative-equations.md)

## Sources

- W. H. Clohessy and R. S. Wiltshire, *Terminal guidance system for satellite rendezvous*, Journal of the Aerospace Sciences 27(9) (1960), 653–658, [doi:10.2514/8.8704](https://doi.org/10.2514/8.8704), Eqs. (9)–(11).
- W. Fehse, *Automated Rendezvous and Docking of Spacecraft*, Cambridge University Press, 2003, [doi:10.1017/CBO9780511543388](https://doi.org/10.1017/CBO9780511543388), Section 3.3.2, Eq. (3.18) (CW state-transition matrix, stated in Fehse's V-bar/$x$, nadir/$z$ axis convention).
- H. D. Curtis, *Orbital Mechanics for Engineering Students*, 4th edition, Butterworth-Heinemann / Elsevier, 2020, [doi:10.1016/C2016-0-02107-1](https://doi.org/10.1016/C2016-0-02107-1), Section 7.4 (Clohessy–Wiltshire state-transition matrix).
