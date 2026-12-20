# Ranked tree automata with equality and disequality constraints

A tree automaton with equality and disequality constraints (AWEDC) consists of a finite ranked alphabet $F$ with at least one constant, a finite state set $Q$, a set $Q_f\subseteq Q$ of final states and a finite set of guarded transitions. A transition $f(q_1,\ldots,q_n)\xrightarrow{c}q$ specifies a symbol $f$ of arity $n$, states $q_1,\ldots,q_n,q\in Q$, and a Boolean guard $c$ comparing subterms at specified addresses. These addresses are relative to the node taking the transition, not to the root of the input tree.

A run on a finite ground term $t$ assigns a transition to each node. At a node labeled $f$ it must assign a transition for $f$ whose input states are the target states of the transitions at its children, in order, and whose guard holds on the input subterm rooted at that node. At a constant the list of input states is empty. A run is accepting when its root transition has target in $Q_f$. The language $L(A)$ of the automaton $A$ consists of the ground terms having at least one accepting run.

## Depends on

- [Bottom-up finite tree automata](../../../omega-automata-and-games/logic-and-tree-automata/bottom-up-finite-tree-automata.md)
- [Equality and disequality tests at positions in a term](subterm-position-tests.md)

## Proof depends on

None.

## Sources

- H. Comon et al., [*Tree Automata Techniques and Applications*](https://florent-jacquemard.github.io/files/tata.pdf), November 18, 2008, §4.2.1, pp. 114–115: the transition format, the input term on which the guard is evaluated, runs by transitions, and acceptance.
