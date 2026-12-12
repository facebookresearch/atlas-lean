# Succinct alternating finite transducers

Let $W=V\sqcup E$ be a finite ordered set of bits: $V$ encodes input letters and $E$ encodes empty moves. For $k\geq 1$, a $k$-track succinct alternating finite transducer is an alternating finite automaton on bit vectors over $W\times\{1,\ldots,k\}$. It has a finite state set $Q$, a positive initial formula $I$ and a negative final formula $F$ over $Q$. Each $q\in Q$ has a transition formula $\Delta(q)$ over the indexed bits and next states, positive in the state variables.

A sequence of letters $b_1,\ldots,b_n$, each a subset of the indexed bits, is accepted if there are sets $S_0,\ldots,S_n\subseteq Q$ with $S_0\models I$, $S_n\models F$, and $b_j\cup S_j\models\Delta(q)$ for every $1\leq j\leq n$ and $q\in S_{j-1}$. For $n=0$, the same set must satisfy both endpoint formulas.

The relation recognized by the transducer consists of the $k$-tuples of words obtained from an accepted sequence. On track $i$, project each letter onto its bits indexed by $i$, remove the index, and erase that letter if any bit of $E$ is set. The remaining letters are subsets of $V$. Thus an empty move is erased separately on each track.

## Depends on

- [Alternating automata on finite words](../../omega-automata-and-games/alternating-automata/alternating-automata-on-finite-words.md)

## Proof depends on

None.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), §§4.1 and 4.3 (runs, track projection, erasure and the recognized relation).
