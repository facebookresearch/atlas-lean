# Safety automaton acceptance

Fix an alphabet $\Sigma$ and a finite set $Q$ of states. A nondeterministic safety
automaton has a set $I\subseteq Q$ of initial states, a transition relation
$T\subseteq Q\times\Sigma\times Q$, and a set $R\subseteq Q$ of rejecting states. The
alphabet need not be finite. There need not be an initial state or a transition from
every state on every letter, and a state can have multiple successors on a letter.

The automaton accepts an infinite word $w$ if and only if there is a state sequence
$q_0,q_1,\ldots$ with $q_0\in I$ and $(q_i,w_i,q_{i+1})\in T$ for every $i\geq 0$,
such that $q_i\notin R$ for every $i\geq 0$. The avoidance condition includes the initial
state. A finite run that gets stuck does not witness acceptance.

## Sources

- W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and P. Parys, [Universal trees grow inside separating automata: quasi-polynomial lower bounds for parity games](https://arxiv.org/abs/1807.10546v2), SODA 2019, §3.2, for acceptance by an infinite run avoiding the rejecting states. The representation here allows a set of initial states and a transition relation that need not be total.
