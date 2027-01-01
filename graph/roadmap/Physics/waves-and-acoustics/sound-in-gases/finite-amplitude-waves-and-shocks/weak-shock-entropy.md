# Cubic entropy rise across a weak normal shock

Consider steady plane normal shocks in a calorically perfect gas, with no heat supplied from outside. Fix the specific gas constant $R>0$ and heat-capacity ratio $\gamma>1$. Take distinct upstream and downstream states satisfying the normal-shock jump conditions, with positive pressure, density and absolute temperature in each state. In the shock frame the gas moves normally from state 1 to state 2.

Let $M_1>1$ be the upstream speed divided by the upstream sound speed, and let $s_1,s_2$ be the two specific entropies. Write $z=M_1^2-1$. As $z\downarrow0$,

$$
\frac{s_2-s_1}{R}=\frac{2\gamma}{3(\gamma+1)^2}\,z^3+O(z^4).
$$

For each fixed $\gamma$ there is a constant $C>0$ such that the absolute remainder does not exceed $Cz^4$ for all sufficiently small positive $z$.

## Depends on

- [Normal-shock jump conditions](../../../fluid-mechanics/perfect-gas-ports/is-normal-shock-jump.md)
- [Specific entropy change of a calorically perfect gas](../../../fluid-mechanics/perfect-gas-ports/specific-entropy-change.md)
- [Ideal-gas sound speed](../speed-of-sound-in-an-ideal-gas.md)

## Proof depends on

- [Normal-shock entropy jump](../../../fluid-mechanics/perfect-gas-ports/shock-entropy-jump.md)

- [Entropy change across the nontrivial branch](../../../fluid-mechanics/perfect-gas-ports/normal-shock-entropy-change.md)
- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- Ames Research Staff, [*Equations, Tables, and Charts for Compressible Flow*](https://ntrs.nasa.gov/citations/19930091059), NACA Report 1135 (1953), (29b)–(30), p. 616, Fig. 1 and (84)–(87), pp. 618–619, and (101), (104), p. 619. The expansion retains the cubic term of (104) and includes its quartic term in the remainder.
