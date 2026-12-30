# Bottom-up finite tree automata

A *ranked alphabet* $\mathcal{F}$ is a finite set of [function symbols tagged with their arities](../../../Logic/first-order-logic/first-order-unification/symbol.md).
A symbol of arity $n \ge 0$ takes $n$ ordered arguments. Write $T(\mathcal{F})$ for the ground terms:
finite trees in which each node has as many children as the arity of its label. If there are no
nullary symbols, there are no ground terms.

A *nondeterministic finite tree automaton* (NFTA) is a tuple $A = (Q, \mathcal{F}, Q_f, \Delta)$.
The state set $Q$ is finite and may be empty, and $Q_f \subseteq Q$ is the set of final states.
The transition rules in $\Delta$ have the form

$$
f(q_0, \ldots, q_{n-1}) \to q,
$$

where $f \in \mathcal{F}$ has arity $n$ and $q_0, \ldots, q_{n-1}, q \in Q$. For $n = 0$ the tuple of
child states is empty. The rule set is finite since both $\mathcal{F}$ and $Q$ are finite.
For a given symbol and tuple of child states, there may be no rule, one rule or several rules.

See [runs](bottom-up-runs-and-languages/is-run.md), [acceptance and the language of an automaton](bottom-up-runs-and-languages/language.md),
[recognizable tree languages](bottom-up-runs-and-languages/is-recognizable.md) and
[deterministic automata](bottom-up-runs-and-languages/deterministic.md).

## Sources

- H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison and M. Tommasi, *Tree Automata Techniques and Applications*, 2008, <https://inria.hal.science/hal-03367725>, Section 1.1 (not read; unverified).
