# Labeling distinguished transitions by their indices

Let $A_N$ be a nearly deterministic **finite** automaton over $\Sigma$. It has one initial state and a transition relation $\delta_1\cup\delta_2$, with $\delta_1$ functional and exactly one $\delta_2$ step in each accepting run. Enumerate $\delta_2$ as $e_1,\ldots,e_m$ and choose $m$ distinct index letters $1,\ldots,m$ outside $\Sigma$.

The deterministic finite automaton $A_D$ in the proof of Lemma 3.8 keeps the initial and final states of $A_N$. On the original alphabet it takes the transitions of $\delta_1$. For each $e_i=(q,a,q')$ it has a transition from $q$ to $q'$ on index letter $i$ in place of $a$. From any state other than $q$, there is no transition on $i$, so reading $i$ there rejects the word. Thus the index is read **instead of** the original letter, not before it.

## Depends on

- [Nearly deterministic automata](nearly-deterministic-pushdown-automata.md)
- [Finite automata in the edit-distance model](edit-distance-between-languages.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, T. A. Henzinger, R. Ibsen-Jensen and J. Otop, [“Edit Distance for Pushdown Automata,” *Logical Methods in Computer Science* 13(3:23), 2017](https://lmcs.episciences.org/3927/pdf#page=10), §2.1 (finite automata), Definition 3.5 and the construction of $A_D$ in the proof of Lemma 3.8, pp. 10–11.
