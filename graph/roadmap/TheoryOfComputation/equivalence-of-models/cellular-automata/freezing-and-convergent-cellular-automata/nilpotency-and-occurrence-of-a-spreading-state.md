# Nilpotency and the occurrence of a spreading state

Let $F$ be a one-dimensional cellular automaton on a finite alphabet $Q$, with a spreading state $s\in Q$: the local rule outputs $s$ whenever $s$ occurs in its input neighborhood. Then $F$ is nilpotent if and only if every configuration has an orbit in which $s$ occurs somewhere at some time. In symbols,

$$
F\text{ is nilpotent}\quad\Longleftrightarrow\quad
\forall c\in Q^{\mathbb Z}\;\exists i\in\mathbb Z\;\exists t\in\mathbb N,\quad F^t(c)_i=s.
$$

## Depends on

- [Cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md)

## Proof depends on

- [Compactness by finite subcovers](../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Sources

- Pierre Guillon and Gaétan Richard, [“Revisiting the Rice Theorem of Cellular Automata”](https://doi.org/10.4230/LIPIcs.STACS.2010.2474), *STACS 2010*, Proposition 2.3, p. 444; §1 defines spreading states.
- Guillaume Theyssier, [“Cold Dynamics in Cellular Automata: a Tutorial”](https://doi.org/10.1007/s11047-022-09886-2), [arXiv:2206.08139v1](https://arxiv.org/abs/2206.08139v1), subsection “Bounded change CA”: the compactness argument for an orbit avoiding the spreading state.
