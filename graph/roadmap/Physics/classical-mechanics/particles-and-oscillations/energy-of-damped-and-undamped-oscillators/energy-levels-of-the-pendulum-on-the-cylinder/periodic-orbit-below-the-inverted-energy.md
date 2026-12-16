# One periodic orbit below the inverted energy

For each energy $0<E<2$, the full level $H^{-1}(E)$ on the pendulum phase cylinder is homeomorphic to a circle. It contains no equilibrium and is the image of one nonconstant periodic trajectory, not a collection of distinct orbits.

## Depends on

- [Normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md)
- [Homeomorphism](../../../../../Topology/topological-spaces/homeomorphism.md)
- [Is Periodic Orbit](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md): in this energy range the angle stays away from the inverted class, so a lift in $(-\pi,\pi)$ describes the closed trajectory in planar coordinates.

## Proof depends on

- [Invariant levels and resting positions of the pendulum](invariant-levels-and-resting-positions.md)

## Expansion

- Prove that solving the energy equation for the velocity gives $H^{-1}(E)=\lbrace([\theta],v):v=\pm\sqrt{2(E-1+\cos\theta)}\rbrace$ (Teschl, 2012, Section 6.7, (6.45) and (6.47), p. 203).
- Prove that for $0<E<2$ the two graphs $v=\pm\sqrt{2(E-1+\cos\theta)}$ over the closed arc $\lbrace\theta:1-\cos\theta\le E\rbrace$ meet exactly at its two turning points, where $v=0$ (not covered in Teschl, 2012, Section 6.7).
- Prove that for $0<E<2$ the level $H^{-1}(E)$ is homeomorphic to a circle (stated without proof in Teschl, 2012, Section 6.7, p. 205).
- Prove that an invariant set homeomorphic to a circle that contains no equilibrium is the orbit of one nonconstant periodic solution (used without proof in Teschl, 2012, Section 6.7, p. 205).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=216), AMS Graduate Studies in Mathematics 140, §6.7, p. 205, classification for $0<E<2$ following (6.48) and the phase portrait.
- The pinned [below-threshold bound](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Equilibria.lean#L280) excludes the top position; it does not identify the entire energy level with a periodic orbit.
