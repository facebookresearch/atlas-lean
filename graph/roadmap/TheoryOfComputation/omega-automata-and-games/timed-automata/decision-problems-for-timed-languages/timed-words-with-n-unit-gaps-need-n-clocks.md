# Timed words with n pairs of letters one time unit apart need n clocks

Let $a$ be a letter and $n \ge 2$ an integer. Let $A_n$ be the set of the finite timed words $t_1 . a . t_2 . a \cdots t_k . a$ over the one-letter alphabet $\{a\}$, with $t_1, \ldots, t_k \in \mathcal{R}$, that have at least $n$ distinct pairs $(i, j)$ of positions with $1 \le i < j \le k$ and $t_{i+1} + t_{i+2} + \cdots + t_j = 1$: there are $n$ pairs of occurrences of $a$, each exactly one time unit apart. Then some [timed automaton over finite timed words](timed-automata-over-finite-timed-words.md) with $n$ clocks accepts $A_n$, but none with fewer than $n$ clocks does.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)

## Proof depends on

Dependencies not recorded.

## Expansion

The proof is in Henzinger, Kopke and Wong-Toi, ICALP 1995 (not read; unverified), to which Finkel refers for these clock bounds in the proof of his Theorem 2 (Section 4); it is not in any text read here.

## Sources

- O. Finkel, "Undecidable problems about timed automata", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2006)*, Lecture Notes in Computer Science 4202, pp. 187–199, Springer, 2006, doi:10.1007/11867340_14 (not read; unverified); read as arXiv:0712.1363v1, <https://arxiv.org/abs/0712.1363v1>: proof of Theorem 2 in Section 4 (the languages $A_n$ and their clock counts, which the source attributes to Henzinger, Kopke and Wong-Toi).
- T. A. Henzinger, P. W. Kopke and H. Wong-Toi, "The expressive power of clocks", in *Automata, Languages and Programming (ICALP 1995)*, Lecture Notes in Computer Science 944, pp. 417–428, Springer, 1995, the result cited by Finkel in the proof of his Theorem 2 (not read; unverified).
