# Precession of the Foucault pendulum's plane of oscillation

In the small-amplitude Foucault model the swing plane turns at the constant rate $-\Omega\sin\lambda$: clockwise seen from above in the northern hemisphere, counter-clockwise in the southern, not at all on the equator, and once per sidereal day at the poles.

Let $\omega_0, \Omega > 0$, $\lambda \in [-\pi/2, \pi/2]$ and $\Omega_z = \Omega\sin\lambda$, and let $\zeta : \mathbb R \to \mathbb C$ solve the [small-amplitude Foucault equation](foucault-pendulum-small-amplitude-equations.md) $\ddot\zeta + 2i\Omega_z\dot\zeta + \omega_0^2\zeta = 0$, with $\zeta = x + iy$ ($x$ east, $y$ north).

**Statement.**

1. (Exact solution of the linear model.) Every solution has the form $\zeta(t) = e^{-i\Omega_zt}\big(Ae^{i\omega t} + Be^{-i\omega t}\big)$ with $A, B \in \mathbb C$ and $\omega = \sqrt{\omega_0^2 + \Omega_z^2}$. Hence $\eta(t) = e^{i\Omega_zt}\zeta(t)$, the position in axes turning at angular velocity $-\Omega_z$ about the vertical, moves on a fixed ellipse (degenerate when $|A| = |B|$), and the axes of that ellipse turn relative to the ground at the rate $-\Omega_z$.
2. (Release from rest.) For $\zeta(0) = a > 0$, $\dot\zeta(0) = 0$, the ellipse has semi-axes $a$ and $a\,|\Omega_z|/\omega$: the motion in the turning axes is a straight swing only to first order in $\Omega_z/\omega$.
3. (Threshold cases.) The precession period is $2\pi/(\Omega|\sin\lambda|)$ for $\lambda \ne 0$, equal to one sidereal day $2\pi/\Omega$ at the poles; at $\lambda = 0$ there is no precession and $\omega = \omega_0$.
4. (First-order model.) Neglecting $\Omega_z^2$ against $\omega_0^2$ gives $\omega = \omega_0$; the precession rate $-\Omega_z$ is unchanged, and the frequency error is $O(\Omega_z^2/\omega_0)$.

The statement concerns the linear model only; the amplitude-dependent precession of the full spherical pendulum, damping and support effects are outside it.

## Depends on

- [Small-amplitude equations of the Foucault pendulum](foucault-pendulum-small-amplitude-equations.md)

## Proof depends on

- [Small-amplitude equations of the Foucault pendulum](foucault-pendulum-small-amplitude-equations.md)

## Expansion

The characteristic equation $r^2 + 2i\Omega_zr + \omega_0^2 = 0$ has roots $r = -i\Omega_z \pm i\omega$, distinct since $\omega > 0$, which gives part 1; $\eta = Ae^{i\omega t} + Be^{-i\omega t}$ traces an ellipse with semi-axes $|A| + |B|$ and $||A| - |B||$. Part 2 solves $A + B = a$, $\omega(A - B) = \Omega_za$. Parts 3 and 4 read off $\Omega_z$ and expand $\omega$.

## Sources

- R. Fitzpatrick, *Newtonian Dynamics*, lecture notes for PHY 336K, University of Texas at Austin, section ["Foucault Pendulum"](https://farside.ph.utexas.edu/teaching/336k/lectures/node59.html), Eqs. (445)–(453): first-order solution, precession rate and its sense in each hemisphere.
- L. Foucault, *Démonstration physique du mouvement de rotation de la Terre au moyen du pendule*, Comptes rendus hebdomadaires des séances de l'Académie des sciences 32, 135–138 (1851).
