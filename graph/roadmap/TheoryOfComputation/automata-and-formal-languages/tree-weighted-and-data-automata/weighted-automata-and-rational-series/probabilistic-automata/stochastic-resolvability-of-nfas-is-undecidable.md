# Stochastic resolvability of NFAs is undecidable

No algorithm decides whether the nondeterminism of a given finite automaton can be resolved by a memoryless randomized choice of transitions so that every word of its language is accepted with probability at least $\lambda$; this holds already for $\lambda = 1/4$.

The notions are those of [memoryless stochastic resolvers](memoryless-stochastic-resolvers.md): a nondeterministic finite automaton $\mathcal{A}$ is *$\lambda$-resolvable* if fixed probabilities for the transitions from each state on each letter turn it into a probabilistic automaton that accepts every word of $L(\mathcal{A})$ with probability at least $\lambda$.

**Theorem (Paul, Purser, Schewe, Tang, Totzke and Yen).** The *$\lambda$-resolvability problem* for NFAs, which asks whether a given NFA is $\lambda$-resolvable, is undecidable (Theorem 3.2 of the source); the reduction uses the fixed threshold $\lambda = 1/4$.

## Depends on

- [Memoryless stochastic resolvers of nondeterministic automata](memoryless-stochastic-resolvers.md)
- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Acceptance of every word with probability one half is undecidable for uniform resolvers](uniform-resolvers-with-probability-one-half-are-undecidable.md)
- [Resolvability with threshold one quarter can force the uniform resolver](nfa-with-forced-uniform-resolver.md)

## Remarks

The source's claims beyond the statement above.

- The problem is decidable for finitely ambiguous automata, and the undecidability carries over to automata on infinite words (abstract and introduction of the source).
- For $\lambda = 1$ resolvability coincides with history-determinism on finite words (introduction of the source).

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32; read as arXiv:2504.10234v2, <https://arxiv.org/abs/2504.10234v2>: Theorem 3.2 (the $\lambda$-resolvability problem is undecidable for NFAs) with its proof and Lemma 3.3, the definitions of stochastic resolvers and $\lambda$-resolvability in Section 2, and the abstract and introduction (finitely ambiguous automata, infinite words, $\lambda = 1$), in the numbering of that version.
