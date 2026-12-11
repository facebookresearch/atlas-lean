# Rotational orbits above the inverted energy

For $E>2$, the pendulum level $H^{-1}(E)$ on the phase cylinder consists of two periodic orbits. One has $v>0$ everywhere and the other has $v<0$ everywhere. Periodicity is for the pair consisting of the angle modulo $2\pi$ and its velocity, not for a real-valued angle increasing or decreasing through successive turns.

## Depends on

- [Normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../../../Analysis/harmonic-analysis/fourier-series/convolutions-and-translates-on-the-circle/t.md)
- [Is Periodic Orbit](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/is-periodic-orbit.md)

## Proof depends on

- [Invariant levels and resting positions of the pendulum](invariant-levels-and-resting-positions.md)

## Expansion

Attach the separation into nonvanishing positive and negative velocity branches and the return on each branch after a whole turn, as used in the supercritical case on p. 205.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=216), AMS Graduate Studies in Mathematics 140, §6.7, pp. 204–205, (6.48) and the phase portrait and closed-orbit assertion for $E>2$, using the energy equation (6.45), p. 203.
- The pinned [above-threshold velocity bound](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Equilibria.lean#L293) gives nonvanishing of the lifted angular velocity; it does not assert periodicity on the phase cylinder.
