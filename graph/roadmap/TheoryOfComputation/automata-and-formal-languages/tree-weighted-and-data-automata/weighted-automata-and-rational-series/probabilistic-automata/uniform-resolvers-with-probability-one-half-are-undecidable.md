# Acceptance of every word with probability one half is undecidable for uniform resolvers

There is no algorithm that decides, given a binary nondeterministic finite automaton $\mathcal A$, whether the probabilistic automaton of its [uniform resolver](memoryless-stochastic-resolvers.md) accepts every word with probability at least $\frac12$. This holds already if only automata are given for which every word is accepted with positive probability.

Equivalently, there is no algorithm that decides, given a probabilistic automaton with transition probabilities in $\{0,\frac12,1\}$, whether some word is accepted with probability greater than $\frac12$.

## Depends on

- [Memoryless stochastic resolvers of nondeterministic automata](memoryless-stochastic-resolvers.md)
- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Expansion

Find the theorem of Gimbert and Oualhadj on strict emptiness to which the cited paper refers, and its locator. The proof compares two binary fractions given by an instance of the correspondence problem.

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32; in the numbering of arXiv:2504.10234v2, Lemma 3.3 and footnote 2 (not read; unverified), for the statement, whose core the paper credits to Gimbert and Oualhadj.
- The proof given with this page is derived here.
