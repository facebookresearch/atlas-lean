# The language of words a^n b^m with m ≤ n is not HD-VASS recognizable in the reachability semantics

A one-dimensional vector addition system with states recognizes the words consisting of some letters $a$ followed by at most as many letters $b$ when an accepting run has to end with every counter at zero, but no history-deterministic system without silent transitions, of any dimension, does.

**Theorem.** Let $L_4 = \{a^n b^m : n, m \in \mathbb N,\ m \le n\}$ over the alphabet $\{a, b\}$. In the reachability semantics, $L_4$ is the language of an $\varepsilon$-free [$1$-VASS](history-deterministic-vector-addition-systems.md), and it is the language of no $\varepsilon$-free history-deterministic VASS of any dimension.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)

## Proof depends on

None.

## Sources

- S. Bose, D. Purser and P. Totzke, "History-deterministic vector addition systems", in *34th International Conference on Concurrency Theory (CONCUR 2023)*, LIPIcs 279, paper 18, 2023, doi:10.4230/LIPIcs.CONCUR.2023.18; read in arXiv:2305.01981v2, with the numbering and pages of that version: Section 2, p. 4 (the classes $k$-$\mathcal N^0$ and $k$-$\mathcal H^0$ and the notation $a^n b^{\le n}$), and Section 3.1, p. 7 (Lemma 5 and its proof).
