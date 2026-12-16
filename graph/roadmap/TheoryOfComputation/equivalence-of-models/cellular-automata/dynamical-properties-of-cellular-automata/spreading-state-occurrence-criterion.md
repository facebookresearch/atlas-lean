# The spreading-state criterion for nilpotency

Let $N$ be a one-dimensional cellular automaton on a finite alphabet $A$ and let $\theta\in A$ be spreading. Then $N$ is nilpotent if and only if every initial configuration has some site at some time in state $\theta$:

$$
\forall x\in A^{\mathbb Z},\quad \exists i\in\mathbb Z,\ \exists j\geq 0,\quad (N^j(x))_i=\theta.
$$

Here $j$ is an integer, and both $i$ and $j$ may depend on $x$.

## Depends on

- [Spreading states of a cellular automaton](spreading-states.md)
- [Nilpotency of a cellular automaton](../is-nilpotent.md)

## Proof depends on

- [Finite patterns and cylinders](../group-foundations/finite-patterns-and-cylinders.md)
- [Compactness of configuration spaces](../group-foundations/topology-of-group-configuration-spaces.md)

## Sources

- Pierre Guillon and Gaétan Richard, [*Revisiting the Rice Theorem of Cellular Automata*](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), STACS 2010, p. 444, Proposition 2.3.
- Julien Cervelle and Pierre Guillon, [*Towards a Rice Theorem on Traces of Cellular Automata*](https://hal.science/hal-00620284v1), MFCS 2007, §4, Proposition 1: the compactness argument for the one-way formulation cited by Guillon and Richard.
