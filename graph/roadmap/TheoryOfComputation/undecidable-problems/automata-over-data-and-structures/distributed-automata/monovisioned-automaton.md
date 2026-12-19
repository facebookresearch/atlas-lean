# Monovisioned distributed automata

Let $A=(Q,\iota,\delta,F)$ be a one-relation distributed automaton: $Q$ is its finite nonempty state set, $\iota$ assigns an initial state to each vertex label, $F\subseteq Q$ is its accepting set, and $\delta(q,S)$ updates a vertex in state $q$ from the set $S\subseteq Q$ of states of its incoming neighbors.

The automaton is **monovisioned** if it has a state $s\in Q\setminus F$ such that, for every $q\in Q$ and $S\subseteq Q$,

$$
|S|>1\quad\text{or}\quad s\in S\quad\text{or}\quad q=s
\quad\Longrightarrow\quad \delta(q,S)=s.
$$

It is the number of *distinct states* that matters, not the number of neighbors. The last two conditions make rejection propagate to successors and make the rejecting state absorbing.

## Depends on

- [Distributed automata in the one-relation presentation](distributed-automata.md)

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §2, pp. 212–213 (initialization), and §5, p. 217 (definition preceding Lemma 6).
