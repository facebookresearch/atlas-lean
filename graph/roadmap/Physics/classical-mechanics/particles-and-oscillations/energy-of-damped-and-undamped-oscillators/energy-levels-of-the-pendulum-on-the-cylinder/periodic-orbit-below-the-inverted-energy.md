# One periodic orbit below the inverted energy

For each energy $0<E<2$, the full level $H^{-1}(E)$ on the pendulum phase cylinder is homeomorphic to a circle. It contains no equilibrium and is the image of one nonconstant periodic trajectory, not a collection of distinct orbits.

## Depends on

- [Normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md)
- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md)
- [Is Periodic Orbit](../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): in this energy range the angle stays away from the inverted class, so a lift in $(-\pi,\pi)$ describes the closed trajectory in planar coordinates.

## Proof depends on

- [Invariant levels and resting positions of the pendulum](invariant-levels-and-resting-positions.md)

## Expansion

Attach the joining of the two velocity branches at their turning points and the fact that the nonvanishing flow traverses the resulting circle, as used in the subcritical case on p. 205.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=216), AMS Graduate Studies in Mathematics 140, §6.7, p. 205, classification for $0<E<2$ following (6.48) and the phase portrait.
- The pinned [below-threshold bound](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Equilibria.lean#L280) excludes the top position; it does not identify the entire energy level with a periodic orbit.
