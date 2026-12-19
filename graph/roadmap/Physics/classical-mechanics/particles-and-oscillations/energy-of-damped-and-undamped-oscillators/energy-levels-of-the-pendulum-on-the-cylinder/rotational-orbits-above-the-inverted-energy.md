# Rotational orbits above the inverted energy

For $E>2$, the pendulum level $H^{-1}(E)$ on the phase cylinder consists of two periodic orbits. One has $v>0$ everywhere and the other has $v<0$ everywhere. Here periodicity means that for some $T>0$ the phase point $([\theta(t+T)],v(t+T))$ equals $([\theta(t)],v(t))$ for every $t$; the real lift of the angle does not repeat.

## Depends on

- [Normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)

## Proof depends on

- [Invariant levels and resting positions of the pendulum](invariant-levels-and-resting-positions.md)

## Expansion

Attach a proof of the two directions: by (6.45) the energy level for $E>2$ has the disjoint graphs $v=\pm\sqrt{2(E-1+\cos\theta)}$, each bounded away from zero. Following either graph through one turn gives the return. Teschl states closedness on the cylinder in §6.7, p. 205; the signed-graph argument spells out that assertion.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=216), AMS Graduate Studies in Mathematics 140, §6.7, pp. 204–205, (6.48) and the phase portrait and closed-orbit assertion for $E>2$, using the energy equation (6.45), p. 203.
- The pinned [above-threshold velocity bound](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Equilibria.lean#L293) gives nonvanishing of the lifted angular velocity; it does not assert periodicity on the phase cylinder.
