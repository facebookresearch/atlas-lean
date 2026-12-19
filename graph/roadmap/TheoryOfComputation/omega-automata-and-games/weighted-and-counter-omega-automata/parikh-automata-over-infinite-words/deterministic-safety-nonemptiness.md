# Nonemptiness of deterministic safety Parikh automata is undecidable

There is no algorithm that decides whether a given deterministic safety Parikh automaton $P$ accepts any infinite word. For an input alphabet $\Sigma$, accepting states $F$ and semilinear constraint $C$, the question is whether some $w\in\Sigma^\omega$ has an infinite run such that **at every prefix length** $n\ge 0$, the state after $n$ letters lies in $F$ and the sum of the first $n$ transition vectors lies in $C$. At $n=0$ these are the initial state and the zero vector.

## Proof sketch

Interpret the same deterministic finite-word Parikh automaton with safety acceptance. Its runs on prefixes of an input word, when they exist, are unique and agree on their shared transitions. Its safety language is therefore exactly the set of its safe words. A nonemptiness test would decide safe-word existence.

## Depends on

- [Parikh automata over infinite words](parikh-automata-over-infinite-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Safe-word existence for deterministic Parikh automata is undecidable](safe-word-undecidability.md)

## Sources

- S. Guha, I. Jecker, K. Lehtinen and M. Zimmermann, [“Parikh Automata over Infinite Words”](https://doi.org/10.4230/LIPIcs.FSTTCS.2022.40), FSTTCS 2022, §3, pp. 40:5–40:6 (safety acceptance), Theorem 13(3), p. 40:9, and Appendix A.1, p. 40:18 (reduction from Lemma 21).
