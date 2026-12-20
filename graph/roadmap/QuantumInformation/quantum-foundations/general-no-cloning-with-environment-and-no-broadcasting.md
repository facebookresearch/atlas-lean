# General no-cloning with environment and no-broadcasting

This node collects the mixed-state generalizations of the no-cloning theorem. In the model of the
cited source, a system $A$ prepared in one of two states $\rho_0, \rho_1$ is joined with an ancilla
$B$ in a fixed standard state and an environment $C$ in a fixed state, and a unitary acts on $ABC$;
every quantum channel arises this way.

## Expansion

1. **No-broadcasting.** Commuting states can be broadcast, and any broadcasting channel preserves fidelity. The converse must connect this preservation to commutativity: for invertible inputs, construct an optimal projective measurement, apply the measurement equality criterion to its lifts to the two output factors, and derive commutativity from the resulting operator identities. The converse must also cover pairs in which either input is singular.
2. **Mixed-state no-cloning.** The cloning criterion rules out cloning pure states represented by unit vectors with $0<\lvert\langle\psi_0,\psi_1\rangle\rvert<1$. To rule out broadcasting these states, one can show that a bipartite state with both marginals equal to a given pure state must be the product of those marginals, or apply the general broadcasting converse. The separate two-state unitary result is a special case, not a proof input.
3. **Unitary dilation.** Establish the finite-dimensional equivalence between a channel from one input system to two copies of its space and a realization that adjoins a fixed blank state and a fixed environment state, applies a fixed unitary, and traces out the environment.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on


- [Monotonicity of fidelity under channels](../quantum-operations/monotonicity-of-fidelity-under-channels.md)
- [Commuting density operators can be broadcast](commuting-states-can-be-broadcast.md)
- [Equality in the measurement bound for fidelity](measurement-fidelity-equality.md)
- [Broadcasting preserves fidelity](broadcasting-preserves-fidelity.md)
- [Cloning criterion for two density operators](mixed-state-cloning-criterion.md)

## Related topics

- [No-cloning theorem for two states](../quantum-operations/no-cloning-two-state.md): the pure-state unitary special case.

## Sources

- H. Barnum, C. M. Caves, C. A. Fuchs, R. Jozsa and B. Schumacher, *Noncommuting mixed states cannot
  be broadcast*, Physical Review Letters 76 (1996); arXiv:quant-ph/9511010 (main theorem: broadcasting
  is possible if and only if the states commute; cloning if and only if they are identical or
  orthogonal). <https://arxiv.org/abs/quant-ph/9511010>
