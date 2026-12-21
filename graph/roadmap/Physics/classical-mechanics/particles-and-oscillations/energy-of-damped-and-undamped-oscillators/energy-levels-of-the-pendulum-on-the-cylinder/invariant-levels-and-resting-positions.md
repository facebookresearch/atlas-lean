# Invariant levels and resting positions of the pendulum

For the normalized pendulum the value $H([\theta(t)],\dot\theta(t))$ is constant along every solution. On the phase cylinder the only equilibria (constant solutions) are $([0],0)$ and $([\pi],0)$. The zero-energy level consists just of the hanging equilibrium; the inverted equilibrium has energy $2$.

## Depends on

- [Normalized pendulum energy on the cylinder](normalized-pendulum-energy-on-the-cylinder.md)

## Proof depends on

- [Rate of change of kinetic energy](../../kinetic-energy-and-power-of-a-force/has-deriv-at-kinetic-energy.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Zero derivative within a closed interval gives a constant function](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md): apply this between any two times after (6.46) gives zero derivative of the energy.

## Expansion

Attach the equilibrium test $v=0$, $\sin\theta=0$ and the trigonometric level calculation on one full turn used in Theorem 6.16 and its pendulum application (§6.7, pp. 204–205).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=216), AMS Graduate Studies in Mathematics 140, §6.7, (6.45)–(6.46), p. 203; Theorem 6.16 and (6.48), p. 204; equilibrium and level-set discussion on p. 205.
- Physlib proves [energy conservation for a smooth lifted solution](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Basic.lean#L854), the [constant-solution test](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Equilibria.lean#L161) and the [energy of the inverted state](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Equilibria.lean#L219) in physical units.
