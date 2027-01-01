# The velocity branches on the separatrix and their asymptotics

On the critical level of the pendulum the velocity is a function of the lifted angle up to sign, and every nonconstant solution is an explicit function of time that tends to the inverted rest position at both ends.

Use the normalized pendulum $\ddot\theta = -\sin\theta$ for a real-valued angle $\theta$, with $[\theta]$ its class modulo $2\pi$, and the energy $H([\theta], v) = \tfrac12 v^2 + 1 - \cos\theta$, as in [normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md).

1. **Velocity branches.** For $-\pi \le \theta \le \pi$, the equation $H([\theta], v) = 2$ holds exactly when

    $$v = 2 \cos(\theta/2) \quad\text{or}\quad v = -2 \cos(\theta/2).$$

    The two branches meet only at $\theta = \pm\pi$, where $v = 0$.

2. **The solutions.** The function $\theta_*(t) = 2 \arcsin(\tanh t)$, $t \in \mathbb{R}$, solves the pendulum equation at energy $2$, with $\dot\theta_*(t) = 2/\cosh t = 2\cos(\theta_*(t)/2)$. It increases strictly, $\theta_*(t) \to \pm\pi$ and $\dot\theta_*(t) \to 0$ as $t \to \pm\infty$. The nonconstant solutions $\theta \colon \mathbb{R} \to \mathbb{R}$ at energy $2$ are exactly the functions

    $$t \mapsto 2\pi k + \theta_*(t - t_0) \quad\text{and}\quad t \mapsto 2\pi k - \theta_*(t - t_0), \qquad k \in \mathbb{Z},\ t_0 \in \mathbb{R}.$$

3. **No finite-time arrival.** A nonconstant solution at energy $2$ does not take a value in $\pi + 2\pi\mathbb{Z}$ at any time.

On the phase cylinder the limit positions $\pi$ and $-\pi$ are the same point, the inverted equilibrium.

## Expansion

A good expansion states:

- the half-angle form of the energy, $H([\theta], v) = \tfrac12 v^2 + 2\sin^2(\theta/2)$, which gives the two branches;
- the values $\sin(\theta_*/2) = \tanh t$ and $\cos(\theta_*/2) = 1/\cosh t$, which give the equation, the energy and the limits of $\theta_*$;
- the uniqueness of the solution with a given position and velocity: it excludes finite-time arrival, and with the constant sign of $\dot\theta$ on
  $(-\pi, \pi)$ it gives the list of all nonconstant solutions.

## Depends on

- [Normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md)
- [Inverting sine on its increasing half-period](../../../../../Analysis/special-functions/elementary-transcendental-functions/principal-real-arcsine/inverting-sine-on-its-increasing-half-period.md), for $\arcsin$
- [Complex hyperbolic tangent](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-tangent.md), at real arguments
- [Complex hyperbolic cosine](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md), at real arguments

## Proof depends on

- [Derivative of the hyperbolic tangent](../../../../../Analysis/special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md)
- [Derivative of the real hyperbolic cosine](../../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/dirichlet-problem-on-a-rectangle/derivative-of-real-hyperbolic-cosine.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md), for the first-order system of $(\theta, \dot\theta)$

## Related results

- [The two separatrix orbits at critical energy](separatrix-orbits-at-critical-energy.md): the orbits of these solutions on the phase cylinder
- [Speeds and energy levels of sine–Gordon travelling waves](../../../../../Analysis/partial-differential-equations/wave-equation-on-the-line/nonlinear-travelling-wave-profiles/speed-and-energy-classes-of-sine-gordon-profiles.md): the same trajectories in the form $2j\pi - \pi + 4\arctan(e^{\pm s})$

## Sources

The branch formula, the explicit solution and the list of solutions are derived here. The reference is for the phase portrait at $E = 2$ and the angular convention.

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=216), AMS Graduate Studies in Mathematics 140, §6.7, (6.48), pp. 204–205 (not read; unverified).
