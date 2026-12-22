# The two separatrix orbits at critical energy

The level $H^{-1}(2)$ consists of the inverted equilibrium $([\pi],0)$ and two nonperiodic trajectories. In the angular lift $-\pi<\theta<\pi$, the two trajectories connect the rest positions $(-\pi,0)$ and $(\pi,0)$ in opposite directions. Those two rest positions represent the same point of the cylinder; each nonconstant trajectory approaches that point at both ends of time. The critical level is the pendulum separatrix.

## Depends on

- [Normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)
- [Is Periodic Orbit](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): the two nonconstant branches in the open angular strip do not return to an earlier phase point; identifying the two limiting rest positions does not turn a branch into a periodic trajectory.

## Proof depends on

- [Invariant levels and resting positions of the pendulum](invariant-levels-and-resting-positions.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md): uniqueness prevents a nonconstant lifted solution from reaching an equilibrium at a finite time.

## Expansion

- Prove that solving the energy equation for the velocity gives $H^{-1}(2)=\lbrace([\theta],v):v=\pm2\cos(\theta/2)\rbrace$ in the lift $-\pi<\theta\le\pi$ (Teschl, 2012, Section 6.7, (6.45) and (6.47), p. 203).
- Prove that the solution through $([\pi],0)$ is constant (stated without proof in Teschl, 2012, Section 6.7, p. 205).
- Prove that a solution on the graph $v=2\cos(\theta/2)$ with $-\pi<\theta<\pi$ never reaches $\theta=\pm\pi$ (not covered in Teschl, 2012, Section 6.7).
- Prove that along $v=2\cos(\theta/2)$ with $-\pi<\theta<\pi$ the angle is strictly increasing, and strictly decreasing along $v=-2\cos(\theta/2)$ (not covered in Teschl, 2012, Section 6.7).
- Prove that a solution whose angle lift is monotone and bounded in $(-\pi,\pi)$ converges, as $t\to\pm\infty$, to an equilibrium of the lifted system (not covered in Teschl, 2012, Section 6.7).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=216), AMS Graduate Studies in Mathematics 140, §6.7, p. 205, classification of $E=2$ in the phase portrait of (6.48), with the angle modulo $2\pi$ convention on p. 204.
