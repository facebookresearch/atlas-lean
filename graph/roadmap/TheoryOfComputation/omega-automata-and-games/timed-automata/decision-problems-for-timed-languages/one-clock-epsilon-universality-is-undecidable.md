# Universality of one-clock timed automata with silent transitions is undecidable

Let $\Sigma$ be a finite alphabet. In the source's convention, a finite timed word is a finite sequence $(a_1,t_1)\cdots(a_n,t_n)$ with $a_i \in \Sigma$ and nonnegative time stamps $0 \le t_1 \le \cdots \le t_n$, so simultaneous letters are allowed. Clock constraints compare the single clock with nonnegative integers. The linked definition page instead uses positive delays, rational guard constants, and no silent transitions; the theorem here is meant in the source's convention.

A one-clock nondeterministic timed automaton with silent transitions over $\Sigma$ is treated as a timed automaton over $\Sigma \cup \{\varepsilon\}$. It accepts a timed word $w$ over $\Sigma$ when it accepts some timed word $v$ over $\Sigma \cup \{\varepsilon\}$ whose timed $\varepsilon$-events can be erased to obtain $w$. The problem of deciding whether such an automaton accepts every finite timed word over $\Sigma$ is undecidable.

## Depends on

- [Timed automata over finite timed words](timed-automata-over-finite-timed-words.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Perfect channel-system reachability is undecidable](perfect-channel-system-reachability-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. For finite words without silent transitions, it proves that "The emptiness problem is decidable for one-clock alternating timed automata" (Theorem 2), that "The complexity of the emptiness problem for one-clock purely universal alternating timed automata is not bounded by a primitive recursive function" (Theorem 3), and that "The complexity of the universality problem for one-clock purely existential alternating (i.e., nondeterministic) timed automata is not bounded by a primitive recursive function" (Corollary 2).

## Sources

- S. Lasota and I. Walukiewicz, "Alternating timed automata", *ACM Transactions on Computational Logic* 9(2), article 10, 27 pages, 2008, doi:10.1145/1342991.1342994; conference version in *Foundations of Software Science and Computation Structures (FoSSaCS 2005)*, Lecture Notes in Computer Science 3441, pp. 250–265, 2005, doi:10.1007/978-3-540-31982-5_16. Read in arXiv:cs/0512031v2: the timed-word convention in Sections 2 and 5, Definitions 11 and 12 (silent transitions and their language), and Theorem 5 with its reduction from Theorem 6.
