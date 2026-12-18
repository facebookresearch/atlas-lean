# Separation of the central two-body Hamiltonian

Let two particles with masses $m_1,m_2>0$ move in $\mathbb R^3$, with kinetic energy $\tfrac12m_1|\dot x_1|^2+\tfrac12m_2|\dot x_2|^2$ and interaction potential $U(|x_1-x_2|)$ smooth at positive separations. Work away from collisions. Set $M=m_1+m_2$, $\mu=m_1m_2/M$ and use the coordinates

$$Q=(m_1x_1+m_2x_2)/M,\qquad q=x_1-x_2.$$

Their conjugate momenta are $P=M\dot Q$ and $p=\mu\dot q$. The full Hamiltonian separates as

$$H(Q,q,P,p)=\frac{|P|^2}{2M}+h(q,p),\qquad h(q,p)=\frac{|p|^2}{2\mu}+U(|q|).$$

Thus $P$ is constant and $Q(t)=Q(0)+tP/M$ on any solution interval containing zero. The remaining Hamiltonian $h$ describes a particle with mass $\mu$ in the radial potential.

## Depends on

- [Hamiltonian Vector Field](../hamiltonian-vector-field.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Legendre transform and hyperregular Lagrangians](../variational-mechanics-and-noether-theory/legendre-transform-and-hyperregular-lagrangian.md): the fiber derivative defines the conjugate momenta, and the Hamiltonian is the Legendre transform in the velocities.

## Proof depends on

- [Equivalence of Euler–Lagrange and Hamiltonian dynamics](../variational-mechanics-and-noether-theory/euler-lagrange-hamilton-equivalence.md): substituting $x_1=Q+(m_2/M)q$ and $x_2=Q-(m_1/M)q$ cancels the mixed kinetic terms. The resulting positive quadratic form in the velocities is hyperregular, so its Legendre transform gives the equivalent separated Hamiltonian dynamics.
- [Hamiltonian Vector Field](../hamiltonian-vector-field.md): $H$ has no dependence on $Q$, and its $P$-derivative is $P/M$, so the center moves uniformly independently of the relative motion.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=258), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §8.5, (8.82)–(8.87) and the decoupling on pp. 247–248; §8.3, (8.39)–(8.43), p. 239. Compare the pinned Physlib [central-force Hamiltonian](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/CentralForce/Basic.lean#L99 "ClassicalMechanics.CentralForce.hamiltonian"), which describes the relative subsystem.
