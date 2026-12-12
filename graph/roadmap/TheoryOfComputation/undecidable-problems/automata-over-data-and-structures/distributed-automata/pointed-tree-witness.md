# A nonempty distributed-automaton language contains a pointed tree

Let $A$ be a distributed automaton on finite, nonempty directed graphs whose vertices have labels in a finite alphabet, with $r\geq 1$ edge relations. Then $A$ accepts some pointed graph if and only if it accepts a directed rooted tree pointed at its root. A directed rooted tree here has pairwise disjoint edge relations and exactly one directed walk from each vertex to the root in their union. No ordering of the incoming neighbors is required.

## Proof sketch

Start with an accepted graph pointed at $v$ and let $t$ be the first time $v$ accepts. Unravel incoming edges from a copy of $v$, copying predecessors afresh on each branch and stopping after $t$ levels. The new root has the same sequence of states as $v$ through round $t$. In the reverse direction the pointed tree is itself a pointed graph.

## Depends on

- [Distributed automata on pointed labeled graphs](distributed-automata.md)

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §2, p. 212 (pointed directed rooted trees), and §5, Lemma 6 and its proof, pp. 217–218.
