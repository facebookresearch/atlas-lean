# Intersection emptiness for deterministic pushdown automata is undecidable

The inputs are two deterministic pushdown automata $M_1,M_2$ over a common finite input alphabet $\Sigma$. Each has a finite state set and a finite stack alphabet. No algorithm decides for every such pair whether $L(M_1)\cap L(M_2)=\varnothing$. Here $L(M_i)$ consists of the finite words read from the initial state and bottom-of-stack symbol to a final state; the final stack content is unrestricted. The problem remains undecidable for real-time, one-turn machines: each transition reads one letter, and along each accepting run the stack height is first nondecreasing and then nonincreasing.

## Proof sketch

Fernau, Wolf and Yamakami reduce the binary Post correspondence problem to **nonemptiness**. A candidate word names a nonempty sequence of dominoes, spells out their two sides, and ends with a proposed reversed concatenation followed by a closing delimiter. One machine stacks the top words and the other stacks the bottom words. Each compares the proposed reversed concatenation with its own stack and reads the closing delimiter at the bottom of the stack to enter its final state. Their languages have a common word exactly when some nonempty sequence of dominoes has equal top and bottom concatenations.

## Depends on

- [Deterministic pushdown automaton](../../../context-free-languages/grammars-and-pushdown-automata/deterministic-context-free-languages/is-deterministic.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the binary Post correspondence problem](../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Sources

- H. Fernau, P. Wolf and T. Yamakami, [“Synchronizing Deterministic Push-Down Automata Can Be Really Hard”](https://doi.org/10.4230/LIPIcs.MFCS.2020.33), *MFCS 2020*, LIPIcs 170, §2 (acceptance), §5 (turns), Theorem 11 and its proof, pp. 33:8–33:9.
- I. De Crescenzo, S. La Torre and Y. Velner, [“Visibly Pushdown Modular Games”](https://doi.org/10.4204/EPTCS.161.22), *GandALF 2014*, EPTCS 161, §3, p. 264 (the intersection problem used for modular games).
