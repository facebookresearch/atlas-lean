# Universal reachability for quantum automata

For a [quantum automaton](quantum-automaton-for-reachability.md) $\mathcal A$,
a state formula $f$ is built from subspaces of the state space using the
Boolean connectives $\neg$, $\wedge$, and $\vee$. A state satisfies an atomic
subspace precisely when it belongs to it. The connectives act on truth
values, so negation means nonmembership, not orthogonal complement. Each
atomic subspace in the input is given by an orthogonal projection matrix
with rational real and imaginary parts in the automaton's fixed basis.

For $\Delta$ one of the four operators below, $\mathcal A \models \Delta f$
means that the indicated condition holds on **every** infinite path of
$\mathcal A$, where $\psi_i$ is the path's state at time $i$:

- $\mathbf F$ (eventually): some $\psi_i$ with $i\ge 0$ satisfies $f$.
- $\mathbf G$ (globally): every $\psi_i$ with $i\ge 0$ satisfies $f$.
- $\mathbf U$ (ultimately forever): there is an index $N\ge 0$ such that
  every $\psi_i$ with $i\ge N$ satisfies $f$.
- $\mathbf I$ (infinitely often): for every $N\ge 0$, some $\psi_i$ with
  $i\ge N$ satisfies $f$.

The index $N$ for $\mathbf U$ can depend on the path. If there are no paths,
all four universal predicates hold vacuously.

## Depends on

- [Quantum automata for reachability](quantum-automaton-for-reachability.md)
- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)

## Proof depends on

None.

## Sources

- Y. Li and M. Ying, “(Un)decidable Problems about Reachability of Quantum
  Systems,” CONCUR 2014, pp. 482–496,
  [doi:10.1007/978-3-662-44584-6_33](https://doi.org/10.1007/978-3-662-44584-6_33);
  [arXiv:1401.6249v1](https://arxiv.org/abs/1401.6249v1), §2.1 (state
  formulas), §2.2 (Definition 2.2), and §2.4 (Problem 2.1 and input convention).
