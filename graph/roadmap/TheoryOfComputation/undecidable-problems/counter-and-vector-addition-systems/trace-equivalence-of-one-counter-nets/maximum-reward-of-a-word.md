# Maximum reward of a word in a finite automaton

Let $A$ have a finite state set $Q$, a finite alphabet $S$, an initial state $q_0$, and finitely many transitions $(p,a,r,q)$ with reward $r\in\mathbb N$. A run on $w=a_1\cdots a_k$ starts at $q_0$ and takes one transition for each successive letter; it can end in any state. Its reward is the sum of its transition rewards. For a word admitting a run, $L(A,w)$ is the **maximum** of these sums. In particular, $L(A,\varepsilon)=0$ for the empty word.

For automata $A$ and $B$ over $S$ for which every word admits a run, reward containment means that $L(A,w)\le L(B,w)$ for every $w\in S^*$.

## Depends on

- [Weighted automata over a semiring](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/weighted-automata-over-a-semiring.md)

## Proof depends on

None.

## Sources

- P. Hofman, R. Mayr and P. Totzke, [“Decidability of weak simulation on one-counter nets”](https://doi.org/10.1109/LICS.2013.26), LICS 2013, pp. 203–212; [extended version](https://arxiv.org/abs/1304.4104v2), §7, Definition 19 and the paragraph following it.
